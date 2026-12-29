/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ProguardConditional.h"

#include <algorithm>
#include <atomic>
#include <charconv>
#include <map>
#include <optional>
#include <set>

#include "Debug.h"
#include "DexAccess.h"
#include "DexAnnotation.h"
#include "DexClass.h"
#include "ProguardRegex.h"
#include "Show.h"
#include "WorkQueue.h"

namespace keep_rules::conditional {
namespace {
using proguard_parser::CapturingRegex;
constexpr size_t BINDING_LIMIT = 1024;

std::string type_name(const DexType* type) {
  auto* cls = type_class(type);
  return (cls != nullptr) ? std::string(cls->get_deobfuscated_name().str())
                          : std::string(type->get_name()->str());
}

bool concrete(const std::string& name) {
  return !name.empty() && name.find_first_of("*?%<>") == std::string::npos;
}

std::vector<const DexType*> parents(const DexClass* cls) {
  std::vector<const DexType*> result;
  if (cls->get_super_class() != nullptr) {
    result.push_back(cls->get_super_class());
  }
  for (const auto* type : *cls->get_interfaces()) {
    result.push_back(type);
  }
  return result;
}

struct Pattern {
  CapturingRegex regex;
  size_t offset;
  Pattern(const std::string& text, bool type, size_t& count)
      : regex(text, type), offset(count) {
    count += regex.capture_count();
  }

  bool match(const std::string& value, Captures& captures) const {
    auto result = regex.match(value);
    if (!result) {
      return false;
    }
    std::copy(
        result->begin(), result->end(),
        captures.begin() + static_cast<Captures::difference_type>(offset));
    return true;
  }
};

using Bindings = std::set<Captures>;

struct BindingPolicy {
  const std::vector<bool>* used;
  bool first_only;
  bool exceeded{false};
};

void insert(Bindings& bindings, Captures captures, BindingPolicy& policy) {
  if (policy.exceeded || (policy.first_only && !bindings.empty())) {
    return;
  }
  if (policy.used != nullptr) {
    for (size_t i = 0; i < captures.size(); ++i) {
      if (!(*policy.used)[i]) {
        captures[i].clear();
      }
    }
  }
  bindings.insert(std::move(captures));
  policy.exceeded |= bindings.size() > BINDING_LIMIT;
}

template <typename Member>
Bindings annotations(const Member* member,
                     const Pattern& pattern,
                     bool required,
                     const Captures& input,
                     BindingPolicy& policy) {
  if (!required) {
    return {input};
  }
  Bindings result;
  auto* set = member ? member->get_anno_set() : nullptr;
  if (set) {
    for (const auto& annotation : set->get_annotations()) {
      if (policy.exceeded || (policy.first_only && !result.empty())) {
        break;
      }
      auto captures = input;
      if (pattern.match(type_name(annotation->type()), captures)) {
        insert(result, std::move(captures), policy);
      }
    }
  }
  return result;
}

std::string signature(const DexField* field) {
  const auto& name = field->get_deobfuscated_name_or_empty();
  return name.empty() ? show(field) : name;
}

std::string signature(const DexMethod* method) {
  const auto* name = method->get_deobfuscated_name_or_null();
  return (name != nullptr) ? std::string(name->str()) : show(method);
}
struct Member {
  MemberSpecification spec;
  bool method;
  Pattern annotation;
  Pattern type;
  Pattern name;
  Pattern arguments;

  Member(const MemberSpecification& spec, bool method, size_t& count)
      : spec(spec),
        method(method),
        annotation(spec.annotationType, true, count),
        type(method && !spec.descriptor.empty()
                 ? spec.descriptor.substr(spec.descriptor.find(')') + 1)
                 : spec.descriptor,
             true,
             count),
        name(spec.name, false, count),
        arguments(method && !spec.descriptor.empty()
                      ? spec.descriptor.substr(1, spec.descriptor.find(')') - 1)
                      : "",
                  true,
                  count) {}

  template <typename DexMember>
  void match(const DexMember* member,
             const Captures& input,
             Bindings& result,
             BindingPolicy& policy) const {
    if (!access_matches(spec.requiredSetAccessFlags,
                        spec.requiredUnsetAccessFlags, member->get_access())) {
      return;
    }
    auto annotated = annotations(member, annotation,
                                 !spec.annotationType.empty(), input, policy);
    if (annotated.empty()) {
      return;
    }
    auto member_signature = signature(member);
    auto colon = member_signature.find(':');
    auto dot = member_signature.rfind('.', colon);
    auto member_name = member_signature.substr(dot + 1, colon - dot - 1);
    auto descriptor = member_signature.substr(colon + 1);
    auto close = method ? descriptor.find(')') : std::string::npos;
    auto member_type = method ? descriptor.substr(close + 1) : descriptor;
    auto args = method ? descriptor.substr(1, close - 1) : "";
    if (method && spec.descriptor.find(')') == 1 && !args.empty()) {
      return;
    }
    for (auto captures : annotated) {
      if (type.match(member_type, captures) &&
          name.match(member_name, captures) &&
          arguments.match(args, captures)) {
        insert(result, std::move(captures), policy);
      }
    }
  }
};

} // namespace

bool ClassIndex::has_type(const std::string& descriptor) const {
  return !concrete(descriptor) || find_type(descriptor) != nullptr;
}

std::vector<DexClass*> ClassIndex::candidates(
    const ClassSpecification& spec) const {
  bool exact =
      !spec.classNames.empty() &&
      std::all_of(spec.classNames.begin(), spec.classNames.end(),
                  [](const auto& name) { return concrete(name.name); });
  std::vector<DexClass*> result;
  if (exact) {
    UnorderedSet<DexClass*> seen;
    for (const auto& name : spec.classNames) {
      if (name.negated) {
        continue;
      }
      const auto* type =
          find_type(proguard_parser::convert_wildcard_type(name.name));
      auto* cls = (type != nullptr) ? type_class(type) : nullptr;
      if ((cls != nullptr) && !cls->is_external() && seen.insert(cls).second) {
        result.push_back(cls);
      }
    }
    return result;
  }
  if (concrete(spec.extendsClassName)) {
    const auto* type = find_type(
        proguard_parser::convert_wildcard_type(spec.extendsClassName));
    return (type != nullptr) ? descendants(type) : result;
  }
  return classes;
}

struct CompiledCondition::Impl {
  ClassSpecification spec;
  size_t count{0};
  Pattern annotation;
  std::vector<Pattern> names;
  std::optional<Pattern> extends_annotation;
  std::optional<Pattern> extends_type;
  std::vector<std::vector<Member>> members;

  explicit Impl(const ClassSpecification& spec)
      : spec(spec), annotation(spec.annotationType, true, count) {
    for (const auto& name : spec.classNames) {
      names.emplace_back(proguard_parser::convert_wildcard_type(name.name),
                         true, count);
    }
    extends_annotation.emplace(spec.extendsAnnotationType, true, count);
    extends_type.emplace(
        spec.extendsClassName.empty()
            ? ""
            : proguard_parser::convert_wildcard_type(spec.extendsClassName),
        true, count);
    std::vector<std::pair<const MemberSpecification*, bool>> ordered;
    ordered.reserve(spec.fieldSpecifications.size() +
                    spec.methodSpecifications.size());
    for (const auto& field : spec.fieldSpecifications) {
      ordered.emplace_back(&field, false);
    }
    for (const auto& method : spec.methodSpecifications) {
      ordered.emplace_back(&method, true);
    }
    std::stable_sort(ordered.begin(), ordered.end(),
                     [](const auto& a, const auto& b) {
                       return a.first->order < b.first->order;
                     });
    for (const auto& [member, method] : ordered) {
      if (!members.empty() && member->order &&
          members.back().front().spec.order == member->order &&
          member->name.empty() && member->descriptor.empty()) {
        auto alternative_count = members.back().front().annotation.offset;
        members.back().emplace_back(*member, method, alternative_count);
        always_assert(alternative_count == count);
      } else {
        members.emplace_back().emplace_back(*member, method, count);
      }
    }
  }

  void hierarchy(const DexClass* cls,
                 const Captures& input,
                 Bindings& result,
                 BindingPolicy& policy) const {
    if (spec.extendsClassName.empty()) {
      insert(result, input, policy);
      return;
    }
    auto pending = parents(cls);
    UnorderedSet<const DexType*> visited;
    while (!pending.empty()) {
      if (policy.exceeded || (policy.first_only && !result.empty())) {
        break;
      }
      const auto* type = pending.back();
      pending.pop_back();
      if (!visited.insert(type).second) {
        continue;
      }
      auto* parent = type_class(type);
      auto anno =
          annotations(parent, *extends_annotation,
                      !spec.extendsAnnotationType.empty(), input, policy);
      for (auto captures : anno) {
        if (extends_type->match(type_name(type), captures)) {
          insert(result, std::move(captures), policy);
        }
      }
      if (parent != nullptr) {
        auto more = parents(parent);
        pending.insert(pending.end(), more.begin(), more.end());
      }
    }
  }

  Bindings match(const DexClass* cls, BindingPolicy& policy) const {
    if (!access_matches(spec.setAccessFlags, spec.unsetAccessFlags,
                        cls->get_access())) {
      return {};
    }
    Captures input(count);
    Bindings guards;
    for (const auto& captures : annotations(
             cls, annotation, !spec.annotationType.empty(), input, policy)) {
      hierarchy(cls, captures, guards, policy);
    }
    if (guards.empty()) {
      return {};
    }
    auto name = type_name(cls->get_type());
    Bindings bindings;
    for (auto captures : guards) {
      for (size_t i = 0; i < names.size(); ++i) {
        if (!names[i].match(name, captures)) {
          continue;
        }
        if (!spec.classNames.at(i).negated) {
          insert(bindings, std::move(captures), policy);
        }
        break;
      }
    }
    for (const auto& group : members) {
      Bindings next;
      for (const auto& captures : bindings) {
        for (const auto& member : group) {
          auto add = [&](const auto& list) {
            for (auto* candidate : list) {
              if (policy.exceeded || (policy.first_only && !next.empty())) {
                break;
              }
              member.match(candidate, captures, next, policy);
            }
          };
          if (member.method) {
            add(cls->get_dmethods());
            add(cls->get_vmethods());
          } else {
            add(cls->get_sfields());
            add(cls->get_ifields());
          }
        }
      }
      bindings = std::move(next);
      if (bindings.empty()) {
        break;
      }
    }
    return bindings;
  }
};

CompiledCondition::CompiledCondition(const ClassSpecification& spec)
    : m_impl(std::make_unique<Impl>(spec)) {}
CompiledCondition::~CompiledCondition() = default;
size_t CompiledCondition::capture_count() const { return m_impl->count; }

std::optional<size_t> CompiledCondition::class_capture() const {
  const auto& names = m_impl->spec.classNames;
  if (names.size() == 1 && !names.front().negated &&
      (names.front().name == "*" || names.front().name == "**")) {
    return m_impl->names.front().offset;
  }
  return std::nullopt;
}

MatchResult CompiledCondition::match(
    const ClassIndex& index,
    bool first_only,
    const std::vector<bool>* used_captures) const {
  always_assert(!used_captures || used_captures->size() == capture_count());
  const auto& spec = m_impl->spec;
  if (!index.has_type(spec.annotationType) ||
      !index.has_type(spec.extendsAnnotationType) ||
      (!spec.extendsClassName.empty() &&
       !index.has_type(
           proguard_parser::convert_wildcard_type(spec.extendsClassName)))) {
    return {};
  }
  auto candidates = index.candidates(spec);
  constexpr size_t CHUNK = 4096;
  auto chunks = (candidates.size() + CHUNK - 1) / CHUNK;
  std::vector<std::vector<Binding>> results(chunks);
  std::atomic<size_t> first{candidates.size()};
  std::atomic<bool> overflow{false};
  auto scan = [&](size_t chunk) {
    for (size_t i = chunk * CHUNK;
         i < std::min((chunk + 1) * CHUNK, candidates.size());
         ++i) {
      if (overflow.load(std::memory_order_relaxed) ||
          (first_only && i >= first.load(std::memory_order_relaxed))) {
        break;
      }
      BindingPolicy policy{used_captures, first_only};
      auto bindings = m_impl->match(candidates[i], policy);
      if (policy.exceeded) {
        overflow.store(true, std::memory_order_relaxed);
        break;
      }
      for (auto captures : bindings) {
        results[chunk].push_back({candidates[i], std::move(captures)});
        if (first_only) {
          auto previous = first.load(std::memory_order_relaxed);
          while (i < previous && !first.compare_exchange_weak(
                                     previous, i, std::memory_order_relaxed)) {
          }
          break;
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
  if (overflow) {
    return {{}, true};
  }
  std::vector<Binding> result;
  for (auto& chunk : results) {
    for (auto& binding : chunk) {
      result.push_back(std::move(binding));
      if (first_only) {
        return {std::move(result)};
      }
    }
  }
  return {std::move(result)};
}

namespace {
struct Template {
  struct Part {
    std::string literal;
    size_t capture;
  };
  std::vector<Part> parts;
  std::string tail;

  Template(const std::string& text,
           size_t count,
           std::string& error,
           std::vector<bool>& used) {
    size_t start = 0;
    for (size_t i = 0; i < text.size(); ++i) {
      if (text[i] != '<' || i + 1 == text.size() || text[i + 1] < '0' ||
          text[i + 1] > '9') {
        continue;
      }
      auto end = text.find('>', i + 1);
      size_t index = 0;
      auto parsed = std::from_chars(
          text.data() + i + 1,
          text.data() + (end == std::string::npos ? text.size() : end), index);
      if (end == std::string::npos || parsed.ec != std::errc{} ||
          parsed.ptr != text.data() + end || index == 0 || index > count) {
        error = "Invalid conditional ProGuard backreference: " +
                text.substr(i, end == std::string::npos ? end : end - i + 1);
        tail = text;
        return;
      }
      used.at(index - 1) = true;
      parts.push_back({text.substr(start, i - start), index - 1});
      i = end;
      start = end + 1;
    }
    tail = text.substr(start);
  }

  bool constant() const { return parts.empty(); }
  std::string render(const Captures& captures) const {
    std::string result;
    for (const auto& part : parts) {
      result += part.literal;
      result += captures.at(part.capture);
    }
    result += tail;
    return result;
  }
};

struct DescriptorTemplate {
  std::vector<Template> types;
  bool method;
  DescriptorTemplate(const std::string& descriptor,
                     size_t count,
                     std::string& error,
                     std::vector<bool>& used)
      : method(!descriptor.empty() && descriptor.front() == '(') {
    for (size_t i = 0; i < descriptor.size();) {
      if (descriptor[i] == '(' || descriptor[i] == ')') {
        ++i;
        continue;
      }
      size_t start = i;
      while (i < descriptor.size() && descriptor[i] == '[') {
        ++i;
      }
      if (i == descriptor.size()) {
        error = "Invalid conditional member descriptor";
        return;
      }
      if (descriptor[i] == 'L') {
        auto end = descriptor.find(';', i);
        if (end == std::string::npos) {
          error = "Invalid conditional member descriptor";
          return;
        }
        i = end + 1;
      } else if (descriptor.compare(i, 3, "***") == 0 ||
                 descriptor.compare(i, 3, "...") == 0) {
        i += 3;
      } else {
        ++i;
      }
      types.emplace_back(proguard_parser::external_type_name(
                             descriptor.substr(start, i - start)),
                         count, error, used);
    }
  }
  bool constant() const {
    return std::all_of(types.begin(), types.end(),
                       [](const auto& type) { return type.constant(); });
  }
  std::string render(const Captures& captures) const {
    if (types.empty()) {
      return "";
    }
    auto descriptor = [&](size_t i) {
      return proguard_parser::convert_wildcard_type(types[i].render(captures));
    };
    if (!method) {
      return descriptor(0);
    }
    std::string result = "(";
    for (size_t i = 0; i + 1 < types.size(); ++i) {
      result += descriptor(i);
    }
    return result + ")" + descriptor(types.size() - 1);
  }
};

struct MemberTemplate {
  Template annotation;
  Template name;
  DescriptorTemplate descriptor;
  MemberTemplate(const MemberSpecification& spec,
                 size_t count,
                 std::string& error,
                 std::vector<bool>& used)
      : annotation(spec.annotationType, count, error, used),
        name(spec.name, count, error, used),
        descriptor(spec.descriptor, count, error, used) {}
  bool constant() const {
    return annotation.constant() && name.constant() && descriptor.constant();
  }
  void render(MemberSpecification& result, const Captures& captures) const {
    result.annotationType = annotation.render(captures);
    std::replace(result.annotationType.begin(), result.annotationType.end(),
                 '.', '/');
    result.name = name.render(captures);
    result.descriptor = descriptor.render(captures);
  }
};

std::unique_ptr<KeepSpec> copy_keep(const KeepSpec& source) {
  auto result = std::make_unique<KeepSpec>();
  result->includedescriptorclasses = source.includedescriptorclasses;
  result->allowshrinking = source.allowshrinking;
  result->allowoptimization = source.allowoptimization;
  result->allowobfuscation = source.allowobfuscation;
  result->mark_classes = source.mark_classes;
  result->mark_conditionally = source.mark_conditionally;
  result->class_spec = source.class_spec;
  result->source_filename = source.source_filename;
  result->source_line = source.source_line;
  return result;
}
} // namespace

struct CompiledKeepTemplate::Impl {
  std::unique_ptr<KeepSpec> source;
  std::string error;
  std::vector<bool> used;
  Template annotation;
  std::vector<Template> names;
  Template extends_annotation;
  Template extends_name;
  std::vector<MemberTemplate> fields;
  std::vector<MemberTemplate> methods;
  Impl(const KeepSpec& spec, size_t count)
      : source(copy_keep(spec)),
        used(count, false),
        annotation(spec.class_spec.annotationType, count, error, used),
        extends_annotation(
            spec.class_spec.extendsAnnotationType, count, error, used),
        extends_name(spec.class_spec.extendsClassName, count, error, used) {
    for (const auto& name : spec.class_spec.classNames) {
      names.emplace_back(name.name, count, error, used);
    }
    for (const auto& field : spec.class_spec.fieldSpecifications) {
      fields.emplace_back(field, count, error, used);
    }
    for (const auto& method : spec.class_spec.methodSpecifications) {
      methods.emplace_back(method, count, error, used);
    }
  }
};
CompiledKeepTemplate::CompiledKeepTemplate(const KeepSpec& spec, size_t count)
    : m_impl(std::make_unique<Impl>(spec, count)) {}
CompiledKeepTemplate::~CompiledKeepTemplate() = default;
std::unique_ptr<KeepSpec> CompiledKeepTemplate::conservative() const {
  auto result = copy_keep(*m_impl->source);
  auto& spec = result->class_spec;
  const Captures stars(m_impl->used.size(), "**"), star(stars.size(), "*");
  if (!m_impl->annotation.constant()) {
    spec.annotationType.clear();
  }
  if (!m_impl->extends_annotation.constant()) {
    spec.extendsAnnotationType.clear();
  }
  if (!m_impl->extends_name.constant()) {
    spec.extendsClassName.clear();
    spec.extendsAnnotationType.clear();
  }
  spec.classNames.clear();
  for (size_t i = 0; i < m_impl->names.size(); ++i) {
    bool negated = m_impl->source->class_spec.classNames[i].negated;
    if (!negated || m_impl->names[i].constant()) {
      spec.classNames.emplace_back(m_impl->names[i].render(stars), negated);
    }
  }
  if (spec.classNames.empty()) {
    spec.classNames = {{"**", false}};
  }
  auto widen = [&](auto& specs, const auto& templates, bool method) {
    for (size_t i = 0; i < specs.size(); ++i) {
      const auto& value = templates[i];
      if (!value.annotation.constant()) {
        specs[i].annotationType.clear();
      }
      specs[i].name = value.name.render(star);
      if (!value.descriptor.constant()) {
        specs[i].descriptor = method ? "(...)***" : "***";
      }
    }
  };
  widen(spec.fieldSpecifications, m_impl->fields, false);
  widen(spec.methodSpecifications, m_impl->methods, true);
  return result;
}

const std::string& CompiledKeepTemplate::error() const { return m_impl->error; }
const std::vector<bool>& CompiledKeepTemplate::used_captures() const {
  return m_impl->used;
}

std::unique_ptr<KeepSpec> CompiledKeepTemplate::resolve(
    const Captures& captures) const {
  always_assert(m_impl->error.empty() &&
                captures.size() == m_impl->used.size());
  auto result = copy_keep(*m_impl->source);
  auto& spec = result->class_spec;
  spec.annotationType = m_impl->annotation.render(captures);
  std::replace(spec.annotationType.begin(), spec.annotationType.end(), '.',
               '/');
  for (size_t i = 0; i < spec.classNames.size(); ++i) {
    spec.classNames[i].name = m_impl->names[i].render(captures);
  }
  spec.extendsAnnotationType = m_impl->extends_annotation.render(captures);
  std::replace(spec.extendsAnnotationType.begin(),
               spec.extendsAnnotationType.end(), '.', '/');
  spec.extendsClassName = m_impl->extends_name.render(captures);
  for (size_t i = 0; i < spec.fieldSpecifications.size(); ++i) {
    m_impl->fields[i].render(spec.fieldSpecifications[i], captures);
  }
  for (size_t i = 0; i < spec.methodSpecifications.size(); ++i) {
    m_impl->methods[i].render(spec.methodSpecifications[i], captures);
  }
  return result;
}
bool CompiledKeepTemplate::class_only_substitution() const {
  auto constant = [](const auto& member) { return member.constant(); };
  return m_impl->annotation.constant() &&
         m_impl->extends_annotation.constant() &&
         m_impl->extends_name.constant() &&
         std::all_of(m_impl->fields.begin(), m_impl->fields.end(), constant) &&
         std::all_of(m_impl->methods.begin(), m_impl->methods.end(), constant);
}

bool CompiledKeepTemplate::constant() const {
  return class_only_substitution() &&
         std::all_of(m_impl->names.begin(), m_impl->names.end(),
                     [](const auto& name) { return name.constant(); });
}

bool CompiledKeepTemplate::targets_matched_classes(size_t capture) const {
  const auto& names = m_impl->source->class_spec.classNames;
  return class_only_substitution() && names.size() == 1 &&
         !names.front().negated &&
         names.front().name == "<" + std::to_string(capture + 1) + ">";
}

std::vector<ClassSpecification::ClassNameSpec>
CompiledKeepTemplate::class_names(const Captures& captures) const {
  auto result = m_impl->source->class_spec.classNames;
  for (size_t i = 0; i < result.size(); ++i) {
    result[i].name = m_impl->names[i].render(captures);
  }
  return result;
}

std::optional<BoundMemberTypes> CompiledKeepTemplate::bind_member_types(
    const std::vector<Binding>& bindings) const {
  if (!m_impl->annotation.constant() ||
      !m_impl->extends_annotation.constant() ||
      !m_impl->extends_name.constant() ||
      !std::all_of(m_impl->names.begin(), m_impl->names.end(),
                   [](const auto& name) { return name.constant(); })) {
    return std::nullopt;
  }
  const DescriptorTemplate* varying = nullptr;
  BoundMemberTypes result{};
  for (bool method : {false, true}) {
    const auto& members = method ? m_impl->methods : m_impl->fields;
    for (size_t i = 0; i < members.size(); ++i) {
      const auto& member = members[i];
      if (!member.annotation.constant() || !member.name.constant()) {
        return std::nullopt;
      }
      if (member.descriptor.constant()) {
        continue;
      }
      if (varying != nullptr) {
        return std::nullopt;
      }
      varying = &member.descriptor;
      result.index = i;
      result.method = method;
    }
  }
  if (varying == nullptr) {
    return std::nullopt;
  }
  for (const auto& binding : bindings) {
    auto descriptor = varying->render(binding.captures);
    if (descriptor.find_first_of("*?%") != std::string::npos ||
        descriptor.find("...") != std::string::npos) {
      return std::nullopt;
    }
    result.descriptors.insert(std::move(descriptor));
  }
  return result;
}

struct BoundClassNames::Impl {
  static constexpr int STAR = 256, DOUBLE_STAR = 257, QUESTION = 258,
                       TYPE_STAR = 259;
  struct Node {
    std::map<int, size_t> edges;
    int repeat{0};
    std::vector<std::pair<size_t, size_t>> ends;
  };
  std::vector<Node> nodes{1};
  std::vector<std::vector<ClassSpecification::ClassNameSpec>> filters;

  static bool accepts(int token, unsigned char ch) {
    if (token == TYPE_STAR) {
      return true;
    }
    if (token == DOUBLE_STAR) {
      return ch != '[';
    }
    return ch != '/' && ch != '[';
  }
  void close(std::vector<size_t>& active) const {
    std::set<size_t> seen(active.begin(), active.end());
    for (size_t i = 0; i < active.size(); ++i) {
      for (const auto& [token, next] : nodes.at(active.at(i)).edges) {
        if ((token == STAR || token == DOUBLE_STAR || token == TYPE_STAR) &&
            seen.insert(next).second) {
          active.push_back(next);
        }
      }
    }
  }
};

BoundClassNames::BoundClassNames(
    const std::vector<std::vector<ClassSpecification::ClassNameSpec>>& names)
    : m_impl(std::make_unique<Impl>()) {
  m_impl->filters = names;
  for (size_t group = 0; group < names.size(); ++group) {
    for (size_t filter = 0; filter < names[group].size(); ++filter) {
      auto pattern =
          proguard_parser::convert_wildcard_type(names[group][filter].name);
      if (pattern == "L*;" || pattern == "L**;") {
        pattern = "***";
      }
      size_t node = 0;
      for (size_t i = 0; i < pattern.size(); ++i) {
        int token = static_cast<unsigned char>(pattern[i]);
        if (pattern[i] == '*') {
          token = Impl::STAR;
          if (i + 1 < pattern.size() && pattern[i + 1] == '*') {
            token = Impl::DOUBLE_STAR;
            ++i;
            if (i + 1 < pattern.size() && pattern[i + 1] == '*') {
              token = Impl::TYPE_STAR;
              ++i;
            }
          }
        } else if (pattern[i] == '?') {
          token = Impl::QUESTION;
        }
        auto [it, inserted] =
            m_impl->nodes[node].edges.try_emplace(token, m_impl->nodes.size());
        auto next = it->second;
        if (inserted) {
          m_impl->nodes.emplace_back();
          if (token == Impl::STAR || token == Impl::DOUBLE_STAR ||
              token == Impl::TYPE_STAR) {
            m_impl->nodes[next].repeat = token;
          }
        }
        node = next;
      }
      m_impl->nodes[node].ends.emplace_back(group, filter);
    }
  }
}
BoundClassNames::~BoundClassNames() = default;
std::vector<size_t> BoundClassNames::match(std::string_view descriptor) const {
  std::vector<size_t> active{0};
  m_impl->close(active);
  for (unsigned char ch : descriptor) {
    std::set<size_t> next;
    for (auto node : active) {
      const auto& state = m_impl->nodes[node];
      if ((state.repeat != 0) && Impl::accepts(state.repeat, ch)) {
        next.insert(node);
      }
      for (const auto& [token, target] : state.edges) {
        if (token == ch ||
            (token == Impl::QUESTION && Impl::accepts(token, ch))) {
          next.insert(target);
        }
      }
    }
    active.assign(next.begin(), next.end());
    if (active.empty()) {
      return {};
    }
    m_impl->close(active);
  }
  std::map<size_t, size_t> first;
  for (auto node : active) {
    for (auto [group, filter] : m_impl->nodes[node].ends) {
      auto [it, inserted] = first.emplace(group, filter);
      if (!inserted) {
        it->second = std::min(it->second, filter);
      }
    }
  }
  std::vector<size_t> result;
  for (auto [group, filter] : first) {
    if (!m_impl->filters[group][filter].negated) {
      result.push_back(group);
    }
  }
  return result;
}

} // namespace keep_rules::conditional
