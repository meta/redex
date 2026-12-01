/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <optional>
#include <span>
#include <variant>
#include <vector>

#include "ControlFlow.h"
#include "MethodClosures.h"
#include "MethodSplittingConfig.h"

class DexType;

namespace method_splitting_impl {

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
using ReturnShape = std::variant<ReturnVoid, ReturnDirect>;

// The shape of one region split. It is decided once and read by the split's
// net saving, its return blocks and proto, and its call block.
class RegionPlan {
 public:
  // `members` are the candidate's closures, one per region. A plan takes
  // exactly one region: several would need the host's switch edited to take
  // each of their cases, which no plan here makes.
  static RegionPlan make(const std::vector<const Closure*>& members,
                         ReturnShape ret);

  const ReturnShape& ret() const { return m_ret; }
  HostSwitchEdit host_switch_edit() const { return m_host_switch_edit; }

  DexType* split_rtype() const;
  // The registers the call block writes the split's result into, with the
  // types it writes.
  std::vector<TypedLiveOut> written_registers() const;
  // The type-refs the split introduces into its dex.
  void collect_refs(std::vector<const DexType*>& type_refs) const;

 private:
  RegionPlan(ReturnShape ret, HostSwitchEdit host_switch_edit)
      : m_ret(ret), m_host_switch_edit(host_switch_edit) {}

  ReturnShape m_ret;
  HostSwitchEdit m_host_switch_edit;
};

// The return shape for a region's typed results, or nullopt when no enabled
// return form can carry them.
std::optional<ReturnShape> plan_region_return(
    const Config& config, std::span<const TypedLiveOut> live_outs);

// The block the region of `member` hands control back to, read from the live
// CFG at emission.
cfg::Block* live_continuation(const Closure& member);

} // namespace method_splitting_impl
