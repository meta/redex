/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <functional>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

#include "ControlFlow.h"
#include "DeterministicContainers.h"
#include "MethodClosures.h"
#include "MethodSplittingConfig.h"

class DexType;

namespace method_splitting_impl {

struct SwitchPartition;

// A register and the type of the value the split returns in it.
struct TypedLiveOut {
  reg_t reg;
  const DexType* type;
};

// What a region split returns. It decides what the split's return blocks
// build and what its call block writes into the host's registers.
struct ReturnVoid {};
// One result, returned directly. A wide value is named by its low register.
struct ReturnDirect {
  TypedLiveOut value;
};
// How the call block turns one element of a returned array back into its
// result. `Plain` uses the loaded value as stored, the only choice for a
// primitive array. `Cast` casts an `Object[]` element to a reference type more
// precise than `Object`. `Box` marks a primitive the split boxed into its
// wrapper; the call block casts it to the wrapper and unboxes it.
enum class Unpack : uint8_t { Plain, Cast, Box };

struct ArrayElement {
  TypedLiveOut value;
  Unpack unpack;
};
// Two or more results packed into one `element[]`, in register order.
struct ReturnArray {
  const DexType* element;
  std::vector<ArrayElement> elements;
};
// The index of the exit the region left by, among its `n` continuations; the
// call block branches on it.
struct ReturnSelector {
  size_t n;
};
using ReturnShape =
    std::variant<ReturnVoid, ReturnDirect, ReturnArray, ReturnSelector>;

// Where the call block sends control after the invoke: to one continuation
// shared by every member, to one per case of a switch group whose members
// continue at different blocks, or to one per exit of a multi-exit region.
struct ExitShared {};
struct ExitPerCase {
  // The distinct blocks the cases continue at. The host gets one call block
  // for each.
  size_t continuations;
};
struct ExitMultiExit {
  size_t n;
};
using ExitPlan = std::variant<ExitShared, ExitPerCase, ExitMultiExit>;

// The shape of one region split. It is decided once and read by the split's
// net saving, its return blocks and proto, and its call block.
class RegionPlan {
 public:
  // `members` are the candidate's closures, one per region. `dispatch` is
  // null for a single region. For several, it partitions the cases of the
  // switch they take by the region head each case leads to.
  // `ret` is what `plan_region_return` picked; a multi-exit region, which has
  // no results, returns the index of the exit it left by instead.
  static RegionPlan make(const std::vector<const Closure*>& members,
                         ReturnShape ret,
                         const SwitchPartition* dispatch);
  // How emission edits the host's switch for a candidate whose `members` and
  // `dispatch` are given as for `make`: the edit `make` puts in the plan.
  // Scoring reads it before the plan exists.
  static HostSwitchEdit host_switch_edit_for(
      const std::vector<const Closure*>& members,
      const SwitchPartition* dispatch);

  const ReturnShape& ret() const { return m_ret; }
  const ExitPlan& exit() const { return m_exit; }
  HostSwitchEdit host_switch_edit() const { return m_host_switch_edit; }

  DexType* split_rtype() const;
  // The registers the call block writes the split's result into, with the
  // types it writes.
  std::vector<TypedLiveOut> written_registers() const;
  // The type-refs and method-refs the split introduces into its dex.
  void collect_refs(std::vector<const DexType*>& type_refs,
                    std::vector<DexMethodRef*>& method_refs) const;

 private:
  RegionPlan(ReturnShape ret, ExitPlan exit, HostSwitchEdit host_switch_edit)
      : m_ret(std::move(ret)),
        m_exit(exit),
        m_host_switch_edit(host_switch_edit) {}

  ReturnShape m_ret;
  ExitPlan m_exit;
  HostSwitchEdit m_host_switch_edit;
};

// Whether the call block may write `live_out` into its register as a value of
// type `t`, which every use after the region and every register the value
// reaches must accept. `live_out.type` is always one such type.
using MayWriteBack =
    std::function<bool(const TypedLiveOut& live_out, const DexType* t)>;

// The element type of one `int[]` or `float[]` that can return two or more
// results, or nullptr when there is none.
const DexType* primitive_array_element(std::span<const TypedLiveOut> live_outs,
                                       const MayWriteBack& may_write_back);

// The kind of array that can return two or more typed results, chosen by the
// category of each value, or nullopt when no array can carry them.
std::optional<ArrayTier> classify_array_tier(
    std::span<const TypedLiveOut> live_outs,
    const MayWriteBack& may_write_back);

// The return shape for a region's typed results, or nullopt when no enabled
// return form can carry them.
std::optional<ReturnShape> plan_region_return(
    const Config& config,
    std::span<const TypedLiveOut> live_outs,
    const MayWriteBack& may_write_back);

// Where control that enters `members` at each member's head leaves them, by
// head. Each member leaves its own region only to its continuation,
// `exit_of`. When that continuation is another member's head, as when one
// cold case falls through into another, the split runs on through that member,
// so control leaves at the first continuation that is no member's head. The
// host's call block for the head must jump there.
UnorderedMap<cfg::BlockId, cfg::Block*> fan_continuations(
    const std::vector<const Closure*>& members,
    const std::function<cfg::Block*(const Closure&)>& exit_of);

// The distinct blocks the call blocks of a region split of `members` jump to,
// in block-id order: every exit of a multi-exit region, else for each head,
// where control leaves the members (`fan_continuations`).
std::vector<cfg::Block*> region_continuations(
    const std::vector<const Closure*>& members);

// The continuations a planned region's call blocks jump to, read from the CFG
// as it is at emission rather than from discovery's record.
struct SharedExit {
  cfg::Block* target;
};
struct PerCaseExits {
  // Case head -> that case's continuation.
  UnorderedMap<cfg::BlockId, cfg::Block*> by_head;
};
struct MultiExits {
  // Id-sorted; the selector value of an exit is its index.
  std::vector<cfg::Block*> targets;
};
using LiveExits = std::variant<SharedExit, PerCaseExits, MultiExits>;

// The continuations of `plan` for its `members` in the current CFG, or nullopt
// when the CFG no longer has the shape the plan was costed for: an earlier
// split in the same method redirected one of their out-edges.
std::optional<LiveExits> resolve_live_exits(
    const RegionPlan& plan, const std::vector<const Closure*>& members);

} // namespace method_splitting_impl
