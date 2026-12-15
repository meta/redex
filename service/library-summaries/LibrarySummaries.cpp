/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "LibrarySummaries.h"

#include <istream>
#include <sstream>
#include <string_view>

#include "Debug.h"
#include "JavaLibrarySummaries.h"
#include "Resolver.h"
#include "Show.h"
#include "SummarySerialization.h"
#include "Trace.h"
#include "TypeUtil.h"

namespace library_summaries {

namespace {

constexpr std::array<std::pair<Slot, std::string_view>, 4> kSlotNames{{
    {Slot::kElem, "elem"},
    {Slot::kKey, "key"},
    {Slot::kVal, "val"},
    {Slot::kArray, "array"},
}};

std::string_view slot_name(Slot slot) {
  for (const auto& [s, name] : kSlotNames) {
    if (s == slot) {
      return name;
    }
  }
  not_reached();
}

std::optional<Slot> parse_slot(std::string_view name) {
  for (const auto& [slot, slot_text] : kSlotNames) {
    if (slot_text == name) {
      return slot;
    }
  }
  return std::nullopt;
}

uint16_t parse_arg(const sparta::s_expr& expr) {
  int32_t index = -1;
  always_assert_log(
      sparta::s_patn({sparta::s_patn("arg"), sparta::s_patn(&index)})
              .match_with(expr) &&
          index >= 0 && index <= UINT16_MAX,
      "Expected (arg #N), got %s", expr.str().c_str());
  return static_cast<uint16_t>(index);
}

Value parse_value(const sparta::s_expr& expr) {
  std::string head;
  sparta::s_expr arg;
  if (sparta::s_patn({sparta::s_patn(&head), sparta::s_patn(arg)})
          .match_with(expr) &&
      head != "arg") {
    auto slot = parse_slot(head);
    always_assert_log(slot.has_value(), "Unknown slot in %s",
                      expr.str().c_str());
    return Value{parse_arg(arg), slot};
  }
  return Value{parse_arg(expr), std::nullopt};
}

Slot parse_slot_atom(const sparta::s_expr& expr) {
  auto slot = expr.is_string() ? parse_slot(expr.get_string()) : std::nullopt;
  always_assert_log(slot.has_value(), "Expected a slot, got %s",
                    expr.str().c_str());
  return *slot;
}

View parse_view(const sparta::s_expr& arg, const sparta::s_expr& slots) {
  View view{parse_arg(arg), {}};
  for (size_t i = 0; i < slots.size(); ++i) {
    std::string source;
    sparta::s_expr slot;
    sparta::s_expr rest;
    always_assert_log(
        sparta::s_patn({sparta::s_patn(slot), sparta::s_patn(&source)}, rest)
                .match_with(slots[i]) &&
            rest.size() <= 1,
        "Expected (SLOT BASE-SLOT [(fill SLOT...)]), got %s",
        slots[i].str().c_str());
    std::optional<Slot> base_slot;
    if (source != "entries") {
      base_slot = parse_slot_atom(sparta::s_expr(source));
    }
    std::vector<Slot> filled;
    if (rest.size() == 1) {
      sparta::s_expr fills;
      always_assert_log(
          sparta::s_patn({sparta::s_patn("fill")}, fills).match_with(rest[0]) &&
              fills.size() > 0,
          "Expected (fill SLOT...), got %s", rest[0].str().c_str());
      for (size_t j = 0; j < fills.size(); ++j) {
        filled.push_back(parse_slot_atom(fills[j]));
      }
    }
    view.slots.push_back({parse_slot_atom(slot), base_slot, std::move(filled)});
  }
  return view;
}

Fresh parse_fresh(const sparta::s_expr& slots) {
  Fresh fresh;
  for (size_t i = 0; i < slots.size(); ++i) {
    sparta::s_expr slot;
    sparta::s_expr value;
    always_assert_log(
        sparta::s_patn({sparta::s_patn(slot), sparta::s_patn(value)})
            .match_with(slots[i]),
        "Expected (SLOT VALUE), got %s", slots[i].str().c_str());
    fresh.slots.push_back({parse_slot_atom(slot), parse_value(value)});
  }
  return fresh;
}

void parse_return(const sparta::s_expr& expr, Summary* summary) {
  sparta::s_expr arg;
  sparta::s_expr rest;
  if (sparta::s_patn({sparta::s_patn("view"), sparta::s_patn(arg)}, rest)
          .match_with(expr)) {
    summary->returned_views.push_back(parse_view(arg, rest));
  } else if (sparta::s_patn({sparta::s_patn("fresh")}, rest).match_with(expr)) {
    summary->returned_fresh.push_back(parse_fresh(rest));
  } else {
    summary->returns.push_back(parse_value(expr));
  }
}

sparta::s_expr arg_s_expr(uint16_t arg) {
  return sparta::s_expr{sparta::s_expr("arg"), sparta::s_expr(int32_t{arg})};
}

sparta::s_expr value_s_expr(const Value& value) {
  if (!value.slot) {
    return arg_s_expr(value.arg);
  }
  return sparta::s_expr{sparta::s_expr(slot_name(*value.slot)),
                        arg_s_expr(value.arg)};
}

sparta::s_expr effect(std::string_view name,
                      std::vector<sparta::s_expr> operands) {
  operands.insert(operands.begin(), sparta::s_expr(name));
  return sparta::s_expr(operands);
}

/*
 * Fails unless `summary` fits the prototype of `method`. Every argument it
 * names exists and is a reference, and every reference argument appears.
 * Slots are taken only of references: `array` only of arrays, the others only
 * of non-arrays, for arguments and returned objects alike. Only a summary of
 * a method with a reference result may contain a `return` effect.
 */
void validate(const DexMethod* method, const Summary& summary) {
  auto check = [&](bool condition, const char* rule) {
    always_assert_log(condition, "Summary of %s violates: %s\n%s", SHOW(method),
                      rule, to_s_expr(summary).str().c_str());
  };
  std::vector<const DexType*> arg_types;
  arg_types.reserve(method->get_proto()->get_args()->size() + 1);
  if (!is_static(method)) {
    arg_types.push_back(method->get_class());
  }
  for (const auto* type : *method->get_proto()->get_args()) {
    arg_types.push_back(type);
  }
  auto fits_slot = [](const DexType* type, Slot slot) {
    return type::is_object(type) &&
           (slot == Slot::kArray) == type::is_array(type);
  };
  UnorderedSet<uint16_t> used;
  auto use = [&](const Value& value) {
    check(value.arg < arg_types.size(), "names existing arguments");
    const auto* type = arg_types[value.arg];
    check(type::is_object(type), "names reference arguments only");
    check(!value.slot || fits_slot(type, *value.slot),
          "takes slots that fit the argument's type");
    used.insert(value.arg);
  };
  for (const auto& insert : summary.inserts) {
    check(insert.into.slot.has_value(), "inserts into a slot");
    use(insert.into);
    use(insert.from);
  }
  for (const auto& compare : summary.compares) {
    use(compare.lhs);
    use(compare.rhs);
  }
  for (const auto& instance_of : summary.instance_ofs) {
    check(type::is_object(instance_of.type), "tests against reference types");
    use(instance_of.value);
  }
  for (const auto* values :
       {&summary.observes, &summary.inerts, &summary.returns}) {
    for (const auto& value : *values) {
      use(value);
    }
  }
  const auto* rtype = method->get_proto()->get_rtype();
  for (const auto& view : summary.returned_views) {
    use(Value{view.base, std::nullopt});
    for (const auto& slot : view.slots) {
      check(fits_slot(rtype, slot.slot), "returns slots that fit the result");
      if (slot.base_slot) {
        use(Value{view.base, slot.base_slot});
      }
      for (auto filled : slot.filled) {
        use(Value{view.base, filled});
      }
    }
  }
  for (const auto& fresh : summary.returned_fresh) {
    for (const auto& slot : fresh.slots) {
      check(fits_slot(rtype, slot.slot), "returns slots that fit the result");
      use(slot.from);
    }
  }
  const bool returns_any = !summary.returns.empty() ||
                           !summary.returned_views.empty() ||
                           !summary.returned_fresh.empty();
  check(!returns_any || type::is_object(rtype),
        "returns only a reference result");
  for (size_t i = 0; i < arg_types.size(); ++i) {
    check(!type::is_object(arg_types[i]) || used.contains(i),
          "names every reference argument");
  }
}

} // namespace

Summary Summary::from_s_expr(const sparta::s_expr& expr) {
  always_assert_log(expr.is_list(), "Expected a list of effects, got %s",
                    expr.str().c_str());
  Summary summary;
  for (size_t i = 0; i < expr.size(); ++i) {
    const auto& item = expr[i];
    sparta::s_expr a;
    sparta::s_expr b;
    if (sparta::s_patn(
            {sparta::s_patn("insert"), sparta::s_patn(a), sparta::s_patn(b)})
            .match_with(item)) {
      summary.inserts.push_back({parse_value(a), parse_value(b)});
    } else if (sparta::s_patn({sparta::s_patn("compare"), sparta::s_patn(a),
                               sparta::s_patn(b)})
                   .match_with(item)) {
      summary.compares.push_back({parse_value(a), parse_value(b)});
    } else if (std::string type;
               sparta::s_patn({sparta::s_patn("instance-of"), sparta::s_patn(a),
                               sparta::s_patn(&type)})
                   .match_with(item)) {
      summary.instance_ofs.push_back(
          {parse_value(a), DexType::make_type(type)});
    } else if (sparta::s_patn({sparta::s_patn("observe"), sparta::s_patn(a)})
                   .match_with(item)) {
      summary.observes.push_back(parse_value(a));
    } else if (sparta::s_patn({sparta::s_patn("inert"), sparta::s_patn(a)})
                   .match_with(item)) {
      summary.inerts.push_back(parse_value(a));
    } else if (sparta::s_patn({sparta::s_patn("return"), sparta::s_patn(a)})
                   .match_with(item)) {
      parse_return(a, &summary);
    } else {
      always_assert_log(false, "Unknown effect %s", item.str().c_str());
    }
  }
  return summary;
}

sparta::s_expr to_s_expr(const Summary& summary) {
  std::vector<sparta::s_expr> effects;
  effects.reserve(summary.inserts.size() + summary.compares.size() +
                  summary.instance_ofs.size() + summary.observes.size() +
                  summary.inerts.size() + summary.returns.size() +
                  summary.returned_views.size() +
                  summary.returned_fresh.size());
  for (const auto& insert : summary.inserts) {
    effects.push_back(effect(
        "insert", {value_s_expr(insert.into), value_s_expr(insert.from)}));
  }
  for (const auto& compare : summary.compares) {
    effects.push_back(effect(
        "compare", {value_s_expr(compare.lhs), value_s_expr(compare.rhs)}));
  }
  for (const auto& instance_of : summary.instance_ofs) {
    effects.push_back(
        effect("instance-of", {value_s_expr(instance_of.value),
                               sparta::s_expr(instance_of.type->str())}));
  }
  for (const auto& value : summary.observes) {
    effects.push_back(effect("observe", {value_s_expr(value)}));
  }
  for (const auto& value : summary.inerts) {
    effects.push_back(effect("inert", {value_s_expr(value)}));
  }
  for (const auto& value : summary.returns) {
    effects.push_back(effect("return", {value_s_expr(value)}));
  }
  for (const auto& view : summary.returned_views) {
    std::vector<sparta::s_expr> slots{arg_s_expr(view.base)};
    for (const auto& slot : view.slots) {
      std::vector<sparta::s_expr> mapping{
          sparta::s_expr(slot_name(slot.slot)),
          sparta::s_expr(slot.base_slot ? slot_name(*slot.base_slot)
                                        : std::string_view("entries"))};
      if (!slot.filled.empty()) {
        std::vector<sparta::s_expr> fills{sparta::s_expr("fill")};
        for (auto filled : slot.filled) {
          fills.emplace_back(slot_name(filled));
        }
        mapping.emplace_back(fills);
      }
      slots.emplace_back(mapping);
    }
    effects.push_back(effect("return", {effect("view", slots)}));
  }
  for (const auto& fresh : summary.returned_fresh) {
    std::vector<sparta::s_expr> slots;
    slots.reserve(fresh.slots.size());
    for (const auto& slot : fresh.slots) {
      slots.push_back(sparta::s_expr{sparta::s_expr(slot_name(slot.slot)),
                                     value_s_expr(slot.from)});
    }
    effects.push_back(effect("return", {effect("fresh", slots)}));
  }
  return sparta::s_expr(effects);
}

LibrarySummaries::LibrarySummaries(
    std::istream& input, const std::vector<std::string_view>& modeled_classes) {
  auto loaded = summary_serialization::read(input, &m_summaries);
  always_assert_log(loaded == m_summaries.size(),
                    "Two summaries describe one method");
  m_ignored = unordered_erase_if(m_summaries, [](const auto& entry) {
    const auto* method = entry.first->as_def();
    if (method == nullptr) {
      TRACE(LIB, 1, "No external class declares %s, ignoring its summary",
            SHOW(entry.first));
      return true;
    }
    validate(method, entry.second);
    return false;
  });
  UnorderedSet<const DexType*> tested;
  for (const auto& [_, summary] : UnorderedIterable(m_summaries)) {
    for (const auto& instance_of : summary.instance_ofs) {
      tested.insert(instance_of.type);
    }
  }
  m_tested_types = unordered_to_ordered(tested, compare_dextypes);
  for (auto name : modeled_classes) {
    const auto* type = DexType::get_type(name);
    if (type != nullptr && type_class(type) != nullptr &&
        type_class(type)->is_external()) {
      m_modeled_classes.insert(type);
    }
  }
}

LibrarySummaries LibrarySummaries::load_java() {
  std::istringstream input{std::string(java_library_summaries())};
  return LibrarySummaries(input, java_modeled_classes());
}

const Summary* LibrarySummaries::find(const DexMethodRef* method) const {
  auto it = m_summaries.find(method);
  return it == m_summaries.end() ? nullptr : &it->second;
}

const Summary* LibrarySummaries::find_virtual(
    const DexMethodRef* method, const DexType* receiver_class) const {
  if (receiver_class != nullptr && !is_modeled(receiver_class)) {
    return nullptr;
  }
  const auto* start =
      receiver_class != nullptr ? receiver_class : method->get_class();
  return *m_virtual_summaries
              ->get_or_create_and_assert_equal(
                  {method, start},
                  [&](const auto&) { return lookup_virtual(method, start); })
              .first;
}

const Summary* LibrarySummaries::lookup_virtual(const DexMethodRef* method,
                                                const DexType* start) const {
  // Up the superclasses, stopping before java.lang.Object, whose virtual
  // methods have no summaries.
  for (const auto* type = start;
       type != nullptr && type != type::java_lang_Object();) {
    const auto* cls = type_class(type);
    if (cls == nullptr || !cls->is_external()) {
      return nullptr;
    }
    const auto* ref =
        DexMethod::get_method(type, method->get_name(), method->get_proto());
    if (const auto* summary = ref == nullptr ? nullptr : find(ref);
        summary != nullptr) {
      return summary;
    }
    if (is_interface(cls)) {
      break;
    }
    type = cls->get_super_class();
  }
  // Then the most specific summarized declarations among the interfaces.
  // Unrelated interfaces can supply equally specific ones; their summaries
  // count only if they agree.
  const auto declarations = find_most_specific_interface_methods(
      type_class(start), method->get_name(), method->get_proto(),
      /* walk_through_super */ true,
      [this](const DexMethod* m) { return find(m) != nullptr; });
  if (!declarations) {
    return nullptr;
  }
  const Summary* result = nullptr;
  for (const auto* declaration : *declarations) {
    const auto* summary = find(declaration);
    if (result != nullptr && !(*result == *summary)) {
      return nullptr;
    }
    result = summary;
  }
  return result;
}

} // namespace library_summaries
