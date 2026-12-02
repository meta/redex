/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <atomic>
#include <compare>
#include <functional>
#include <memory>
#include <optional>
#include <vector>

#include "ConcurrentContainers.h"
#include "DeterministicContainers.h"
#include "DexStore.h"
#include "MethodClosures.h"
#include "MethodSplittingConfig.h"
#include "MethodSplittingStats.h"
#include "NeverInlineEligibility.h"
#include "RefChecker.h"
#include "RegionPlan.h"
#include "SplitNetSaving.h"

namespace api {
class AndroidSDK;
} // namespace api

namespace method_splitting_impl {

// One `RefChecker` per store, created up front and shared for the whole run:
// `RefChecker` memoizes `check_type` in concurrent maps and takes the store
// index as its only per-method input, so a per-method instance would throw the
// memo away on every method of every splitting iteration.
class StoreRefCheckers {
 public:
  // A null `min_sdk_api` makes every EXTERNAL type fail the check, so a missing
  // api file leaves the checkers maximally conservative rather than permissive.
  StoreRefCheckers(const DexStoresVector& stores,
                   bool normal_primary_dex,
                   const api::AndroidSDK* min_sdk_api);

  // Each `RefChecker` points into `m_xstores`.
  StoreRefCheckers(const StoreRefCheckers&) = delete;
  StoreRefCheckers& operator=(const StoreRefCheckers&) = delete;
  StoreRefCheckers(StoreRefCheckers&&) = delete;
  StoreRefCheckers& operator=(StoreRefCheckers&&) = delete;

  const RefChecker& get(const DexType* type) const {
    return *m_ref_checkers[m_xstores.get_store_idx(type)];
  }

 private:
  XStoreRefs m_xstores;
  std::vector<std::unique_ptr<RefChecker>> m_ref_checkers;
};

// Where a candidate ranks in phase-2 selection and in its dex's emission
// order. With region splitting on, a candidate whose net saving was evaluated
// and is positive is ranked by it (`net_tier`): every region, and every suffix
// whose net saving was evaluated and pays. The candidate that pays most wins an
// overlap, whatever its kind, and wins any overlap against a size-ranked
// suffix, a Hot one included.
// Every other suffix comes after. The emission order ranks those suffixes by
// the size product `split_size * original_size / (split_size +
// remaining_size)`; phase-2 selection orders them by `suffix_nodes` instead.
// Only a compiled host's candidates are evaluated: on any other host every net
// would be only `-dex_added`, which would rank the cheapest single-case splits
// ahead of the switch group that takes them all.
struct SelectionRank {
  bool net_tier;
  double key;
  SplitKind kind;
  // How many nodes of the reduced CFG (which collapses each loop into one
  // node) a suffix spans; a suffix that holds another's entry contains it,
  // and so spans more. 0 for a region.
  size_t suffix_nodes;
};

// The order of two ranks in phase-2 selection, `less` when `a` goes first:
// - candidates ranked by net saving go ahead of the rest;
// - of two suffixes that are not, the one spanning more nodes goes first,
//   because it contains the other when they overlap; their keys are not read;
// - otherwise the larger key goes first;
// - on an equal key, a suffix goes first, because its call block just returns
//   what the split returns: it needs no jump back into the host and stores no
//   results into host registers;
// - of two suffixes with an equal key, the one spanning more nodes goes first.
// `precedes_by_identity` tells equivalent ranks apart.
std::weak_ordering compare_selection_rank(const SelectionRank& a,
                                          const SelectionRank& b);

// The order of two ranks in a dex's emission order: as
// `compare_selection_rank`, except that it never reads `suffix_nodes`. Two
// suffixes that are not ranked by net saving go by key, and two suffixes with
// an equal key are equivalent whatever nodes they span.
std::weak_ordering compare_emission_rank(const SelectionRank& a,
                                         const SelectionRank& b);

// The order of two candidates of one method whose ranks are equivalent: a
// single entry before a switch group, then by id, then by head ids, then by
// region size. `id()` is not unique: every switch group off one switch
// predecessor shares it. Head ids tell every other pair apart except the
// regions one head can give (see `RegionStrategy`), and the nearer of two such
// regions holds fewer blocks. So this is a total order.
template <typename Candidate>
bool precedes_by_identity(const Candidate& a, const Candidate& b) {
  if (a.is_switch() != b.is_switch()) {
    return a.is_switch() < b.is_switch();
  }
  if (a.id() != b.id()) {
    return a.id() < b.id();
  }
  auto a_heads = a.head_ids();
  auto b_heads = b.head_ids();
  if (a_heads != b_heads) {
    return a_heads < b_heads;
  }
  return a.region_block_count() < b.region_block_count();
}

// The orders candidates are visited in once their ranks are set.
enum class CandidateOrder : uint8_t {
  // Phase-2 selection over one method's candidates, by
  // `compare_selection_rank`.
  Selection,
  // Emission over one dex's selected candidates: by emission rank, then by
  // method, then a single entry before a switch group, then by DESCENDING id,
  // which keeps the names suffix splits get, then by head ids. Split names are
  // numbered in this order.
  Emission,
};

// Whether `a` goes before `b` in `Order`. In selection, `precedes_by_identity`
// decides the candidates the order's rule leaves tied.
template <CandidateOrder Order, typename Candidate>
bool precedes(const Candidate& a, const Candidate& b) {
  const auto order = Order == CandidateOrder::Emission
                         ? compare_emission_rank(a.rank, b.rank)
                         : compare_selection_rank(a.rank, b.rank);
  if (std::is_neq(order)) {
    return std::is_lt(order);
  }
  if constexpr (Order == CandidateOrder::Emission) {
    const auto* a_method = a.method_closures->method;
    const auto* b_method = b.method_closures->method;
    if (a_method != b_method) {
      return compare_dexmethods(a_method, b_method);
    }
    if (a.is_switch() != b.is_switch()) {
      return a.is_switch() < b.is_switch();
    }
    if (a.id() != b.id()) {
      return a.id() > b.id();
    }
    return a.head_ids() < b.head_ids();
  }
  return precedes_by_identity(a, b);
}

// Represents a single argument to a method closure. It must either have a type,
// to pass the register value through a parameter, or a simple definition, which
// must be const opcode.
struct ClosureArgument {
  reg_t reg;
  const DexType* type;
  IRInstruction* def;
};

// This data structure either represents the code following a single block, or a
// set of cases of a switch. It is "splittable" as it has been ensured that this
// part of the given method can in fact be split into a separate method.
struct SplittableClosure {
  std::shared_ptr<MethodClosures> method_closures;
  cfg::Block* switch_block;
  std::vector<const Closure*> closures;
  // The ids of the closures' head blocks. A split that takes several cases of
  // `switch_block` takes the switch's edges into these blocks.
  UnorderedSet<cfg::BlockId> grouped_heads;
  std::vector<ClosureArgument> args;
  SelectionRank rank;
  SplitKind kind{SplitKind::Suffix};
  size_t added_code_size;
  std::optional<HotSplitKind> hot_split_kind;
  bool is_large_packed_switch{false};
  bool creates_large_sparse_switch{false};
  bool destroys_large_packed_switch{false};
  // The region split's shape. Set when this closure was produced by
  // `RegionStrategy`; nullopt for suffix closures.
  std::optional<RegionPlan> region_plan;
  // The net saving of a net-gated candidate, carried to emission, where the
  // candidate's fate is recorded with it.
  std::optional<ClosureNetTerms> net_terms;
  // The code units of the closures' blocks. The candidate's fate counts these
  // code units.
  size_t covered_code_units{0};
  // The code a region split copies while the host keeps it.
  size_t duplicated_dex_code_units{0};
  // Whether only a net gate's lowered size floors admit the candidate.
  bool below_legacy_floors{false};

  int is_switch() const { return switch_block != nullptr ? 1 : 0; }

  bool is_region() const { return kind == SplitKind::Region; }

  // Not unique: for a switch-group candidate this is the switch block's id,
  // and every group off one switch predecessor shares it; the regions grown
  // from one head share their head's id. Comparators must add further
  // tie-breaks -- see `head_ids()` and `region_block_count()`.
  size_t id() const {
    if (switch_block != nullptr) {
      return switch_block->id();
    }
    return only(closures)->target->id();
  }

  // Head-block ids in `closures` order, a tie-break between candidates. A
  // region switch group's closures are sorted by target id; a suffix switch
  // group's may be in case-key order instead. Either order is deterministic.
  // Computed on demand, because only rare exact ties read it.
  std::vector<cfg::BlockId> head_ids() const { return head_ids(closures); }

  // How many blocks the regions of `closures` hold, the tie-break between the
  // regions one head can give. 0 for a suffix.
  size_t region_block_count() const { return region_block_count(closures); }

  static size_t region_block_count(
      const std::vector<const Closure*>& closures) {
    size_t n = 0;
    for (const auto* c : closures) {
      if (c->region) {
        n += c->region->members.blocks().size();
      }
    }
    return n;
  }

  // The head-block ids of `closures`, in order, also for a candidate that is
  // not a `SplittableClosure` yet.
  static std::vector<cfg::BlockId> head_ids(
      const std::vector<const Closure*>& closures) {
    std::vector<cfg::BlockId> ids;
    ids.reserve(closures.size());
    for (const auto* c : closures) {
      ids.push_back(c->target->id());
    }
    return ids;
  }

  std::vector<const DexType*> get_arg_types() const;
};

// Selects splittable closures for a given set of methods based of configured
// costs. `stats` receives the fate of every candidate dropped on the way.
// Methods marked `no_optimizations` are left unchanged; when
// `concurrent_splittable_no_optimizations_methods` is not null, it receives
// each such method large enough to be considered, with its size in code units.
ConcurrentMap<DexType*, std::vector<SplittableClosure>>
select_splittable_closures_based_on_costs(
    const ConcurrentSet<DexMethod*>& methods,
    const Config& config,
    const StoreRefCheckers& store_ref_checkers,
    InsertOnlyConcurrentSet<const DexMethod*>* concurrent_hot_methods,
    InsertOnlyConcurrentMap<DexMethod*, size_t>*
        concurrent_splittable_no_optimizations_methods,
    Stats& stats);

// True when `method` calls SoLoader's or NativeLoader's `loadLibrary` or
// `loadLibraryUnsafe`. Such methods are never split.
bool has_load_library_call(const DexMethod* method);

// How hot a split of `closures` is: `Hot` when a block entering them and their
// target are both hot, `HotCold` when only a block entering them is, and `Cold`
// when none is.
HotSplitKind classify_hot_split_kind(
    const std::vector<const Closure*>& closures);

// Selects splittable closures for a given set of methods from all contained
// top-level switch cases.
InsertOnlyConcurrentMap<DexMethod*, std::vector<SplittableClosure>>
select_splittable_closures_from_top_level_switch_cases(
    const std::vector<DexMethod*>& methods, size_t max_live_in);

// Why `RareSuffixSelection` selected nothing in a method.
struct RareSuffixSelectionStats {
  // The method must not be split: it is marked no_optimizations or
  // should_not_outline, or loads a native library.
  std::atomic<size_t> unsplittable{0};
  // No splittable suffix of the method runs rarely enough.
  std::atomic<size_t> no_rare_suffix{0};
  // With suffixes that return admitted, the method's entry carries no block
  // count, so only suffixes that never return are considered.
  std::atomic<size_t> no_block_counts{0};
  // With suffixes that return admitted, the method's entry count is zero: the
  // method never ran, so only suffixes that never return are considered.
  std::atomic<size_t> method_never_ran{0};
  // Suffixes that return and run rarely enough, considered for splitting.
  std::atomic<size_t> returning_suffixes{0};
  // Methods with no compiled copy before any split, so that no split of them
  // saves compiled code.
  std::atomic<size_t> no_compiled_copies{0};
  // Suffixes whose split would change how many compiled copies of their method
  // there are.
  std::atomic<size_t> copies_changed{0};
  // Every such suffix makes fewer than the required runtime calls.
  std::atomic<size_t> too_few_runtime_calls{0};
  // The candidate evaluation dropped every remaining suffix; `Stats` records
  // why, per suffix.
  std::atomic<size_t> not_splittable{0};
};

// Selects, in each of the given methods, the suffixes that run rarely and
// make at least `min_suffix_runtime_calls` invokes or allocations: the
// suffixes that never return, typically because they end in a throw, and,
// with `max_returning_suffix_ratio`, the suffixes that return but whose
// entry's block count is at most that ratio of the method entry's (a method
// whose entry carries no count, or a count of zero because it never ran, gets
// none of these). A split leaves a call in every compiled copy, which pays
// only when the suffix's own calls, each compiled to a call sequence plus the
// stack map ART keeps for it, outweigh it; a suffix that, say, only reads a
// field and throws is about as cheap as the call that would replace it. Each
// suffix goes through the candidate evaluation MethodSplittingPass's suffixes
// go through, under `config`, and is kept only when `split_net_saving` finds a
// positive net saving with the compiled copies of its method before the split
// and after it. `compiled_copies(method, shape)` gives the compiled copies of
// `method` with a body of `shape`, as ArtProfileWriterPass measures it once
// each `unreachable` is lowered; it is asked about the method before any split
// and as each split would leave it. `stats` records the fate of every suffix
// evaluated. Methods must have no try blocks. A suffix is classified as hot,
// hot-cold or cold as MethodSplittingPass does; see `classify_hot_split_kind`.
//
// RareSuffixMethodSplittingPass's selector; it lives here because it builds
// on this file's selection helpers (`to_splittable_closures`,
// `host_blocks_kept`).
//
// The analysis normalizes a copy of each method's code. A method keeps its
// original code unless something is selected, in which case it gets the
// normalized copy the selected closures refer to, until `finish` or the
// destructor gives every method that was not split its original code back.
class RareSuffixSelection {
 public:
  RareSuffixSelection(
      const std::vector<DexMethod*>& methods,
      const Config& config,
      size_t min_suffix_runtime_calls,
      std::optional<float> max_returning_suffix_ratio,
      const std::function<size_t(const DexMethod*,
                                 const never_inline_analysis::CalleeShape&)>&
          compiled_copies,
      const StoreRefCheckers& store_ref_checkers,
      Stats& stats,
      RareSuffixSelectionStats& selection_stats);
  RareSuffixSelection(const RareSuffixSelection&) = delete;
  RareSuffixSelection& operator=(const RareSuffixSelection&) = delete;
  RareSuffixSelection(RareSuffixSelection&&) = delete;
  RareSuffixSelection& operator=(RareSuffixSelection&&) = delete;
  ~RareSuffixSelection();

  // The selected closures, keyed by the type of the class of their method.
  const ConcurrentMap<DexType*, std::vector<SplittableClosure>>&
  splittable_closures() const {
    return m_splittable_closures;
  }

  size_t selected_method_count() const { return m_original_code.size(); }

  // Gives every selected method that `split` does not contain its original
  // code back, and drops the closures, which refer to code that may be gone.
  void finish(const ConcurrentSet<DexMethod*>& split) &&;

 private:
  ConcurrentMap<DexType*, std::vector<SplittableClosure>> m_splittable_closures;
  ConcurrentMap<DexMethod*, std::unique_ptr<IRCode>> m_original_code;
};

} // namespace method_splitting_impl
