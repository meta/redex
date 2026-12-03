/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "RegionPlan.h"

#include "Debug.h"
#include "DexClass.h"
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

} // namespace

RegionPlan RegionPlan::make(const std::vector<const Closure*>& members,
                            ReturnShape ret) {
  always_assert(members.size() == 1);
  always_assert(members.front() != nullptr &&
                members.front()->region.has_value());
  return RegionPlan(ret, HostSwitchEdit::None);
}

DexType* RegionPlan::split_rtype() const {
  if (std::holds_alternative<ReturnVoid>(m_ret)) {
    return type::_void();
  }
  return const_cast<DexType*>(std::get<ReturnDirect>(m_ret).value.type);
}

void RegionPlan::collect_refs(std::vector<const DexType*>& type_refs) const {
  // The return type is a type-ref of the split's proto whatever it is,
  // primitives and `void` included. The dex dedups it when it is already
  // present.
  type_refs.push_back(split_rtype());
}

std::vector<TypedLiveOut> RegionPlan::written_registers() const {
  if (const auto* direct = std::get_if<ReturnDirect>(&m_ret)) {
    return {direct->value};
  }
  return {};
}

std::optional<ReturnShape> plan_region_return(
    const Config& config, std::span<const TypedLiveOut> live_outs) {
  if (live_outs.empty()) {
    return ReturnVoid{};
  }
  // Discovery caps a region at one result that the host reads afterwards.
  always_assert(live_outs.size() == 1);
  if (type::is_wide_type(live_outs[0].type) && !config.region_wide_result) {
    return std::nullopt;
  }
  return ReturnDirect{.value = live_outs[0]};
}

cfg::Block* live_continuation(const Closure& member) {
  // A region leaves only to its continuation, and its exits still agree here.
  // Selection keeps no candidate whose entry is among a kept candidate's
  // blocks, nor one whose blocks hold the entry of a kept candidate ranked by
  // net saving, and it ranks every region by net saving, ahead of every
  // candidate that is not. So an earlier split in the same method has its
  // entries outside this region. If it takes one entry, it redirects every edge
  // into that entry, all of this region's included. If it takes cases of a
  // switch, it redirects only that switch's edges into them, and that switch is
  // not a member here: every case of a member's switch leads to a member or to
  // the continuation, and a switch split takes at least two cases, so one of
  // them would be a member.
  auto exits = current_exit_targets(member);
  always_assert_log(exits.size() == 1,
                    "region at B%zu leaves to %zu blocks in the live CFG",
                    member.target->id(), exits.size());
  assert_region_boundary(exits.front());
  return exits.front();
}

} // namespace method_splitting_impl
