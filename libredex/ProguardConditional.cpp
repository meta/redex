/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ProguardConditional.h"

#include <algorithm>
#include <atomic>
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

} // namespace keep_rules::conditional
