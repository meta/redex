/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "RegionPlan.h"

#include <algorithm>

#include "Debug.h"
#include "DexClass.h"
#include "SplitNetSaving.h"
#include "TypeUtil.h"

namespace method_splitting_impl {

namespace {

// The region's CURRENT successors outside the region, read from the CFG as it
// is now rather than from the blocks discovery recorded. Emission is
// single-threaded and handles candidates one at a time, so an EARLIER split in
// the same method may already have redirected one of this region's out-edges,
// typically into that split's own call block. The continuation discovery
// recorded is then unreachable but not deleted. Wiring this region's call
// block to it would make it reachable again: its body runs again and the
// eviction it was split out for is undone. Nothing asserts, because the
// revived code is byte-identical. Sorted by id for determinism.
std::vector<cfg::Block*> current_exit_targets(const Closure& member) {
  UnorderedSet<cfg::Block*> exits;
  for (auto* e : member.region->members.exit_edges()) {
    exits.insert(e->target());
  }
  return unordered_to_ordered(
      exits, [](cfg::Block* a, cfg::Block* b) { return a->id() < b->id(); });
}

// A continuation that reads the result of an instruction the split copied
// has nothing left to read.
void assert_region_boundary(const cfg::Block* exit) {
  always_assert_log(can_be_region_boundary(exit),
                    "region exit B%zu starts with move-result or "
                    "move-exception",
                    exit->id());
}

// A primitive goes into an `Object[]` boxed and comes back unboxed. For a
// reference, `aget-object` already yields an `Object`, so the element needs a
// `check-cast` on the way back exactly when its type is more precise than
// `Object`.
Unpack object_element_unpack(const DexType* t) {
  if (!type::is_object(t)) {
    return Unpack::Box;
  }
  return t != type::java_lang_Object() ? Unpack::Cast : Unpack::Plain;
}

// The distinct blocks of `by_head`.
size_t count_distinct(const UnorderedMap<cfg::BlockId, cfg::Block*>& by_head) {
  UnorderedSet<const cfg::Block*> blocks;
  for (const auto& [head, b] : UnorderedIterable(by_head)) {
    blocks.insert(b);
  }
  return blocks.size();
}

} // namespace

UnorderedMap<cfg::BlockId, cfg::Block*> fan_continuations(
    const std::vector<const Closure*>& members,
    const std::function<cfg::Block*(const Closure&)>& exit_of) {
  UnorderedMap<cfg::BlockId, const Closure*> member_at_head;
  UnorderedSet<cfg::BlockId> member_blocks;
  for (const auto* c : members) {
    // If two grouped closures shared a head, the switch edges into that head
    // would have two continuations.
    const bool head_is_new = member_at_head.emplace(c->target->id(), c).second;
    always_assert_log(head_is_new, "two grouped closures share head block B%zu",
                      c->target->id());
    for (auto* b : c->region->members.blocks()) {
      member_blocks.insert(b->id());
    }
  }
  UnorderedMap<cfg::BlockId, cfg::Block*> by_head;
  for (const auto* c : members) {
    const Closure* at = c;
    // A member's continuation strictly post-dominates its head
    // (`grow_to_rejoin`), so the walk never comes back to a member it left and
    // takes at most one step per member.
    for (size_t steps = 0;; steps++) {
      always_assert_log(steps < members.size(),
                        "the continuations of the fan at B%zu form a cycle",
                        c->target->id());
      auto* exit = exit_of(*at);
      // Region discovery ends every region at a real block (`SingleExit`).
      always_assert(exit != nullptr);
      auto it = member_at_head.find(exit->id());
      if (it == member_at_head.end()) {
        // A region is entered only at its head.
        always_assert_log(!member_blocks.contains(exit->id()),
                          "continuation B%zu enters a grouped region below "
                          "its head",
                          exit->id());
        by_head.emplace(c->target->id(), exit);
        break;
      }
      at = it->second;
    }
  }
  return by_head;
}

std::vector<cfg::Block*> region_continuations(
    const std::vector<const Closure*>& members) {
  const auto& front = *members.front()->region;
  if (front.is_multi_exit()) {
    // A multi-exit region is never part of a switch group. Its call block
    // branches to each of its continuations.
    always_assert(members.size() == 1);
    return front.continuations();
  }
  const auto by_head = fan_continuations(
      members, [](const Closure& c) { return c.region->rejoin_block(); });
  UnorderedSet<cfg::Block*> blocks;
  for (const auto& [head, b] : UnorderedIterable(by_head)) {
    blocks.insert(b);
  }
  return unordered_to_ordered(
      blocks, [](cfg::Block* a, cfg::Block* b) { return a->id() < b->id(); });
}

RegionPlan RegionPlan::make(const std::vector<const Closure*>& members,
                            ReturnShape ret,
                            const SwitchPartition* dispatch) {
  always_assert(!members.empty());
  for (const auto* c : members) {
    always_assert(c != nullptr && c->region.has_value());
  }
  // A switch group has a dispatching switch (`dispatch`) and several members;
  // a single region has neither.
  const bool fan = dispatch != nullptr;
  always_assert(fan == (members.size() > 1));
  const auto& front = *members.front()->region;
  ExitPlan exit = ExitShared{};
  if (front.is_multi_exit()) {
    // Its only result is the selector: a value outliving a multi-exit region
    // is refused at discovery.
    always_assert(!fan && std::holds_alternative<ReturnVoid>(ret));
    const size_t n = front.continuations().size();
    always_assert(n >= 2);
    ret = ReturnSelector{.n = n};
    exit = ExitMultiExit{.n = n};
  } else if (fan && std::holds_alternative<ReturnVoid>(ret)) {
    const size_t continuations = region_continuations(members).size();
    if (continuations > 1) {
      exit = ExitPerCase{.continuations = continuations};
    }
  }
  // A switch group returns at most one value, directly; only a single region
  // returns an array.
  always_assert(!fan || std::holds_alternative<ReturnVoid>(ret) ||
                std::holds_alternative<ReturnDirect>(ret));
  // `host_switch_edit_for` reads a shared exit from the continuations alone,
  // so a switch group that returns a value must continue at one block.
  always_assert(!fan || std::holds_alternative<ReturnVoid>(ret) ||
                region_continuations(members).size() == 1);
  return RegionPlan(std::move(ret), exit,
                    host_switch_edit_for(members, dispatch));
}

HostSwitchEdit RegionPlan::host_switch_edit_for(
    const std::vector<const Closure*>& members,
    const SwitchPartition* dispatch) {
  if (dispatch == nullptr) {
    return HostSwitchEdit::None;
  }
  // A switch group with one shared continuation that also takes the switch's
  // default edge can delete its grouped case keys from the host switch: a
  // deleted key falls through to the default, which goes to the call block.
  // Otherwise each grouped edge is retargeted to the call block. Per-case call
  // blocks need every grouped edge, so a group with them always retargets.
  return region_continuations(members).size() == 1 && dispatch->default_grouped
             ? HostSwitchEdit::DeleteGrouped
             : HostSwitchEdit::Retarget;
}

DexType* RegionPlan::split_rtype() const {
  if (std::holds_alternative<ReturnVoid>(m_ret)) {
    return type::_void();
  }
  if (const auto* direct = std::get_if<ReturnDirect>(&m_ret)) {
    return const_cast<DexType*>(direct->value.type);
  }
  if (const auto* array = std::get_if<ReturnArray>(&m_ret)) {
    return type::make_array_type(const_cast<DexType*>(array->element));
  }
  always_assert(std::holds_alternative<ReturnSelector>(m_ret));
  return type::_int();
}

void RegionPlan::collect_refs(std::vector<const DexType*>& type_refs,
                              std::vector<DexMethodRef*>& method_refs) const {
  // The return type is a type-ref of the split's proto whatever it is,
  // primitives and `void` included. The dex dedups it when it is already
  // present.
  type_refs.push_back(split_rtype());
  if (const auto* array = std::get_if<ReturnArray>(&m_ret)) {
    for (const auto& e : array->elements) {
      switch (e.unpack) {
      case Unpack::Plain:
        break;
      case Unpack::Cast:
        type_refs.push_back(e.value.type); // check-cast target
        break;
      case Unpack::Box: {
        // The wrapper is the class of both method-refs, which charges it
        // together with their prototypes (`account_for_added_split_method`).
        auto* wrapper = type::get_boxed_reference_type(e.value.type);
        method_refs.push_back(type::make_value_of_method_for_type(wrapper));
        method_refs.push_back(type::make_unboxing_method_for_type(wrapper));
        break;
      }
      }
    }
  }
}

std::vector<TypedLiveOut> RegionPlan::written_registers() const {
  if (const auto* direct = std::get_if<ReturnDirect>(&m_ret)) {
    return {direct->value};
  }
  std::vector<TypedLiveOut> out;
  if (const auto* array = std::get_if<ReturnArray>(&m_ret)) {
    out.reserve(array->elements.size());
    for (const auto& e : array->elements) {
      out.push_back(e.value);
    }
  }
  return out;
}

// A primitive array holds only `int` values or only `float` values, stored
// with the plain `aput` and loaded with the plain `aget`, which gives each
// result the element type when the call block stores it into its register.
// So a `Z`, `B`, `C` or `S` result fits an `int[]` only where an `int` may
// take its place: not where a use after the region needs the narrow type.
const DexType* primitive_array_element(std::span<const TypedLiveOut> live_outs,
                                       const MayWriteBack& may_write_back) {
  // An array return carries at least two results.
  always_assert(live_outs.size() >= 2);
  for (const auto* element : {type::_int(), type::_float()}) {
    if (std::all_of(live_outs.begin(), live_outs.end(),
                    [&](const TypedLiveOut& lo) {
                      return may_write_back(lo, element);
                    })) {
      return element;
    }
  }
  return nullptr;
}

// An `int[]` or `float[]` takes only `int`s or only `float`s. Its plain `aget`
// stores the element type into the result's register, so a `Z`/`B`/`C`/`S`
// result goes into an `int[]` only where an `int` may take its place;
// elsewhere such values are boxed instead, and the unbox stores their own
// type. A `long[]` or
// `double[]` likewise takes only `long`s or only `double`s, and a plain
// `Object[]` takes references only. Any other mixture is boxed, unless it holds
// a wide value: boxing has no wide path, so such a mixture gets no array. A set
// that a typed array or a plain `Object[]` can carry is never boxed instead,
// even with that array's flag off.
std::optional<ArrayTier> classify_array_tier(
    std::span<const TypedLiveOut> live_outs,
    const MayWriteBack& may_write_back) {
  // An array return carries at least two results.
  always_assert(live_outs.size() >= 2);
  auto every = [&](auto pred) {
    return std::all_of(live_outs.begin(), live_outs.end(),
                       [&](const TypedLiveOut& lo) { return pred(lo.type); });
  };
  const auto* first = live_outs[0].type;
  const bool uniform = every([&](const DexType* t) { return t == first; });
  if (primitive_array_element(live_outs, may_write_back) != nullptr) {
    return ArrayTier::Primitive;
  }
  if (uniform && type::is_wide_type(first)) {
    return ArrayTier::Wide;
  }
  if (every([](const DexType* t) { return type::is_object(t); })) {
    return ArrayTier::Object;
  }
  if (!every([](const DexType* t) { return !type::is_wide_type(t); })) {
    return std::nullopt;
  }
  return ArrayTier::Boxed;
}

std::optional<ReturnShape> plan_region_return(
    const Config& config,
    std::span<const TypedLiveOut> live_outs,
    const MayWriteBack& may_write_back) {
  if (live_outs.empty()) {
    return ReturnVoid{};
  }
  if (live_outs.size() == 1) {
    if (type::is_wide_type(live_outs[0].type) && !config.region_wide_result) {
      return std::nullopt;
    }
    return ReturnDirect{.value = live_outs[0]};
  }
  auto tier = classify_array_tier(live_outs, may_write_back);
  if (!tier || !is_array_tier_enabled(config, *tier)) {
    return std::nullopt;
  }
  ReturnArray array{.element = nullptr, .elements = {}};
  array.elements.reserve(live_outs.size());
  switch (*tier) {
  case ArrayTier::Primitive:
    // The call block stores every result as the element's type.
    array.element = primitive_array_element(live_outs, may_write_back);
    for (const auto& lo : live_outs) {
      array.elements.push_back(ArrayElement{
          .value = TypedLiveOut{.reg = lo.reg, .type = array.element},
          .unpack = Unpack::Plain});
    }
    break;
  case ArrayTier::Wide:
    // Uniform: every result has the element's type.
    array.element = live_outs[0].type;
    for (const auto& lo : live_outs) {
      array.elements.push_back(
          ArrayElement{.value = lo, .unpack = Unpack::Plain});
    }
    break;
  case ArrayTier::Object:
  case ArrayTier::Boxed:
    array.element = type::java_lang_Object();
    for (const auto& lo : live_outs) {
      array.elements.push_back(
          ArrayElement{.value = lo, .unpack = object_element_unpack(lo.type)});
    }
    break;
  }
  return array;
}

std::optional<LiveExits> resolve_live_exits(
    const RegionPlan& plan, const std::vector<const Closure*>& members) {
  always_assert(!members.empty());
  if (std::holds_alternative<ExitMultiExit>(plan.exit())) {
    const auto& front = *members.front();
    auto exits = current_exit_targets(front);
    // The plan was costed for `n` exits, with one selector value and one
    // dispatch arm each; a different count no longer matches that cost.
    if (exits.size() != std::get<ExitMultiExit>(plan.exit()).n) {
      return std::nullopt;
    }
    for (const auto* t : exits) {
      assert_region_boundary(t);
    }
    return MultiExits{std::move(exits)};
  }
  // Each member still leaves only to its continuation. Selection keeps no
  // candidate whose entry lies among a kept candidate's blocks, nor one whose
  // blocks hold the entry of a kept candidate ranked by net saving, and it
  // ranks every region by net saving, ahead of every candidate that is not.
  // So an earlier split in the same method has its entries outside these
  // regions. If it takes one entry, it redirects every edge into that entry,
  // all of a member's included. If it takes cases of a switch, it redirects
  // only that switch's edges into them, and that switch is in no member: every
  // case of a member's switch leads into the member or to its continuation,
  // and a switch split takes at least two cases, so one of them would be in
  // the member.
  //
  // For the same reason, the members of a switch group still continue where
  // they did when the group was costed: at one block, or for a group with
  // per-case exits, at one block each. The checks below that ask are
  // defensive.
  auto by_head = fan_continuations(members, [](const Closure& c) {
    auto exits = current_exit_targets(c);
    always_assert_log(exits.size() == 1,
                      "region at B%zu leaves to %zu blocks in the live CFG",
                      c.target->id(), exits.size());
    return exits.front();
  });
  cfg::Block* shared = nullptr;
  bool agree = true;
  for (const auto* c : members) {
    auto* exit = by_head.at(c->target->id());
    assert_region_boundary(exit);
    if (shared == nullptr) {
      shared = exit;
    } else if (exit != shared) {
      agree = false;
    }
  }
  // A per-case plan whose cases happen to continue at one block gets one
  // shared call block, while its net saving charged one per continuation: an
  // over-charge, which is safe.
  if (agree) {
    return SharedExit{shared};
  }
  // A plan costed for one shared continuation does not survive its members
  // continuing at different blocks. Nor does a per-case plan whose members now
  // continue at more blocks than it has call blocks charged for.
  const auto* per_case_plan = std::get_if<ExitPerCase>(&plan.exit());
  if (per_case_plan == nullptr) {
    return std::nullopt;
  }
  if (count_distinct(by_head) > per_case_plan->continuations) {
    return std::nullopt;
  }
  return PerCaseExits{std::move(by_head)};
}

} // namespace method_splitting_impl
