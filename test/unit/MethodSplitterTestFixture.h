/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

// Test-fixture helpers for MethodSplittingPass. Provides builders that produce
// canonical CFG shapes (hot-cold-hot, multi-block hammock, etc.) so individual
// tests don't re-spell long S-expression bodies, and a few utility
// functions for running the splitter and collecting results.
//
// Vocabulary:
//   - hot / cold -- block hotness per source-block weights
//   - hammock -- single-entry single-exit cold subgraph
//   - rejoin -- the post-dominator block where execution rejoins the
//     hot path after the region invoke; must contain at least one
//     non-return instruction or `normalize_cfg_for_splitting` will merge
//     it into the cold predecessor
//   - k -- number of live-out registers from the region body
//

// This header MUST NOT include `RedexTest.h` -- that header transitively
// defines a non-inline global which causes duplicate-symbol linker
// errors when two `.cpp` files in the same `redex_test` target both
// pull it in.

#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <initializer_list>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexStore.h"
#include "IROpcode.h"
#include "MethodSplitter.h"
#include "MethodSplittingConfig.h"
#include "TypeUtil.h"

namespace method_splitting_test {

// Source-block weight strings used by the builders. Hot blocks get
// `kHotWeights` in their `.src_block` directive; cold blocks get
// `kColdWeights`.
inline constexpr std::string_view kHotWeights = "(1.0 1.0)";
inline constexpr std::string_view kColdWeights = "(0.0 0.0)";

// A non-return instruction suitable for placing first in a rejoin
// block to keep `normalize_cfg_for_splitting` from merging the rejoin into
// the cold predecessor. Returns a single S-expression instruction.
std::string nonMergeableRejoin();

// Build a chain of `n_instrs` `sput` instructions to distinct static
// fields on `LFoo;`, each 2 code units. Block hotness comes from the
// enclosing `.src_block`, not from this chain, so the same primitive
// serves hot filler and cold bodies alike. `field_prefix` keeps two
// chains in one method writing distinct fields.
//
// Names are exactly `<field_prefix>_<i>`, with nothing else in the name, so
// `countFieldRefs` with that prefix counts this chain and no other.
std::string sputChain(size_t n_instrs,
                      std::string_view field_prefix = "f",
                      std::string_view reg = "v0");

// A `sput` to a static int field is 2 code units.
inline constexpr size_t kSputCodeUnits = 2;

// A `sputChain` of approximately `code_units` code units, rounded UP to whole
// sputs. Rounding down could leave a body one code unit short of a floor; it
// would be rejected, and that test failure looks just like a missing feature.
// Contains no branches, so it serves as a cold body and, inside a hot
// `.src_block`, as hot filler that cannot add a new candidate head.
std::string sizedChain(size_t code_units,
                       std::string_view field_prefix = "c",
                       std::string_view reg = "v0");

// Hot code at a region's continuation: the rest of the method, which stays in
// the host. A hot-cold suffix that takes the region's cold code must also copy
// this code. Without it, the continuation holds only a few instructions, so a
// suffix could take the same cold code nearly as cheaply, and a fixture's
// region would not be the better split. The code stores fields `cont_*` from
// the int register `reg`.
std::string hotContinuation(size_t code_units, std::string_view reg = "v0");

// Oversize, in code units like every size floor in the splitter
// (`min_region_evicted_code_units`, the remaining-size floor): large enough
// that a plain cold region clears every floor and the cost model (checked by
// `Calibration_PlainColdRegionSplitsAtOversize`).
inline constexpr size_t kOversizeCodeUnits = 400;

// A code-unit count at the scale of real cold regions. An option that works at
// oversize but fails here is a cost-model finding, not a missing feature.
inline constexpr size_t kRealisticCodeUnits = 60;

// Measured code units of a body S-expression, via the same
// `estimate_code_units` the splitter uses. Lets a test assert its own sizing
// rather than trusting `sizedChain`'s arithmetic.
size_t measureCodeUnits(std::string_view body_sexpr);

// Build a hot-cold-hot CFG template: hot prefix -> if-eqz -> (cold body
// | hot rejoin) -> return-void. The cold body is exactly `cold_body`
// (an S-expression of instructions); the rejoin contains a
// `nonMergeableRejoin()` instruction before the return.
//
// `sig` is the method signature (e.g. `"(I)V"`); the cold body must
// be consistent with it (the default fixtures use `v0` as the
// if-eqz reg).
//
// The method reference inside each emitted `.src_block` is the fixed
// placeholder `LFoo;.bar:<sig>`, which does NOT name the class the method ends
// up on: `make_test_class` appends a uniquifying counter (`LFoo0;`, `LDetA1;`),
// so the two never match. That is sound only because nothing in the splitter
// reads `SourceBlock::src` -- it reads the vals. If a consumer ever keys on the
// method reference (grouping, dedup, profile derivation), these builders must
// take the resolved class name instead of hardcoding it.
std::string hotColdHotCfg(std::string_view cold_body,
                          std::string_view sig = "(I)V");

// Build a 3-block hammock: entry branches to one of two cold body
// blocks, both rejoin at a hot block.
std::string multiBlockHammockCfg(std::string_view body_a,
                                 std::string_view body_b,
                                 std::string_view body_c);

// Count instructions reachable from the entry of `m` that reference a field
// named `<marker>_<i>`, to tell which emitted method a `sputChain` body ended
// up in.
//
// `marker` must be exactly the `field_prefix` the chain was built with: the
// name must continue with `_`, so the marker `bd` does not count the chains
// `bd1` to `bd4`. A marker that names no chain counts 0, which an
// `EXPECT_EQ(count, 0u)` cannot tell from a correct placement, so pair such a
// check with a positive count of the same chain elsewhere. A chain built with
// the empty prefix is uncounted padding by convention: its names `_<i>` match
// only the empty marker.
//
// Only reachable instructions count: a split is built by deep-copying the
// host, so blocks outside the split survive in its CFG, unreachable, until a
// later `simplify()` drops them.
size_t countFieldRefs(DexMethod* m, std::string_view marker);

// Default Config for splitter unit tests: lowers the `min_*` size thresholds
// and raises `split_block_size` so test-sized CFGs aren't gated. Thresholds
// only; every capability stays at its C++ default.
method_splitting_impl::Config splitterTestConfig();

// `splitterTestConfig()` with region splitting enabled.
// Every region option stays at its C++ default.
method_splitting_impl::Config regionTestConfig();

// `c` with every suffix split refused by its size floors. For a test whose
// input ART would reject: a suffix split copies the rejected code, and the type
// check every split gets when it is built stops the run.
method_splitting_impl::Config withoutSuffixSplits(
    method_splitting_impl::Config c);

// One region option, as a test switches it. `name` is its bound option name.
// `required` lists the options that `Config::validate` requires on while this
// one is on. `without` keeps every configuration it builds valid: it also turns
// off every option that requires a named one. `only` keeps its configurations
// valid by also turning on what a named one requires.
struct Capability {
  std::string_view name;
  bool method_splitting_impl::Config::* flag;
  std::span<const std::string_view> required;

  void set(method_splitting_impl::Config& c, bool on) const { c.*flag = on; }
  bool is_on(const method_splitting_impl::Config& c) const { return c.*flag; }
};

namespace capability_detail {

inline constexpr std::array<std::string_view, 1> kAggregation{
    "region_aggregation"};

} // namespace capability_detail

// Every region option. A test fails when `MethodSplittingPass` binds a
// `region_*` option that has no entry here.
inline constexpr auto kCapabilities = std::to_array<Capability>({
    {"region_aggregation",
     &method_splitting_impl::Config::region_aggregation,
     {}},
    {"region_aggregation_different_rejoin",
     &method_splitting_impl::Config::region_aggregation_different_rejoin,
     capability_detail::kAggregation},
    {"region_multi_primitive_array",
     &method_splitting_impl::Config::region_multi_primitive_array,
     {}},
    {"region_multi_object_array",
     &method_splitting_impl::Config::region_multi_object_array,
     {}},
    {"region_multi_boxed_array",
     &method_splitting_impl::Config::region_multi_boxed_array,
     {}},
    {"region_wide_result",
     &method_splitting_impl::Config::region_wide_result,
     {}},
    {"region_multi_wide_array",
     &method_splitting_impl::Config::region_multi_wide_array,
     {}},
    {"region_multiple_exits",
     &method_splitting_impl::Config::region_multiple_exits,
     {}},
    {"region_try_with_handler",
     &method_splitting_impl::Config::region_try_with_handler,
     {}},
    {"region_cyclic", &method_splitting_impl::Config::region_cyclic, {}},
    {"region_hot_loop_interior",
     &method_splitting_impl::Config::region_hot_loop_interior,
     {}},
});

// The flags of every array return: without them a region returns at most one
// value.
inline constexpr auto kMultiOutputTiers = [] {
  std::array<std::string_view, method_splitting_impl::kArrayTierFlags.size()>
      names{};
  for (size_t i = 0; i < names.size(); i++) {
    for (const auto& cap : kCapabilities) {
      if (cap.flag == method_splitting_impl::kArrayTierFlags[i].flag) {
        names[i] = cap.name;
      }
    }
  }
  return names;
}();
static_assert(std::none_of(kMultiOutputTiers.begin(),
                           kMultiOutputTiers.end(),
                           [](std::string_view n) { return n.empty(); }),
              "every array return flag needs a row in kCapabilities");

// The entry of `kCapabilities` named `name`.
const Capability& capability(std::string_view name);

// `regionTestConfig()` with every region option off.
method_splitting_impl::Config allCapabilitiesOff();

// `allCapabilitiesOff()` with the named options (and what they require) on.
method_splitting_impl::Config only(
    std::initializer_list<std::string_view> names);

// `regionTestConfig()` with the named options (and what requires them) off.
method_splitting_impl::Config without(
    std::initializer_list<std::string_view> names);

// `without` for a group of options, such as `kMultiOutputTiers`, plus `names`.
method_splitting_impl::Config without(
    std::span<const std::string_view> group,
    std::initializer_list<std::string_view> names = {});

// The options `c` has on, for failure messages and for telling two
// configurations apart.
std::string describeCapabilities(const method_splitting_impl::Config& c);

// One-call splitter invocation result; tests filter by `SplitKind`
// enum rather than by name substring (avoids the `$hot$` vs
// `$hot_cold$` overlap trap).
struct SplitResult {
  std::vector<DexMethod*> region_splits;
  std::vector<DexMethod*> suffix_splits;
  method_splitting_impl::StatsSnapshot stats;
  // The host method (`bar`) after splitting, modified in place, so tests can
  // check the launchpad emitted into it.
  DexMethod* main_method{nullptr};
  // Field markers per block, snapshotted BEFORE splitting rewrote the host.
  UnorderedMap<cfg::BlockId, std::vector<std::string>> block_markers;
  // One record per candidate, over every iteration, in the order the fates
  // were decided: its kind, heads, net saving, fate and iteration.
  std::vector<method_splitting_impl::CandidateEvaluation> evaluations;
};

// What became of one head (`seed` in the code: a cold block with a hot
// predecessor) in the first iteration. Either discovery refused it, with a
// discovery outcome and, when one block decided it, that block's reason; or
// discovery passed it on as a region closure. It is read off the evaluation
// records: a head's records are the region records of the first iteration whose
// only head is that block. There are several when the head gave several regions
// (see `RegionStrategy`), and they agree that discovery passed it on.
struct SeedDisposition {
  cfg::BlockId seed;
  // nullopt when discovery passed the head on.
  std::optional<method_splitting_impl::CandidateFate> refused;
  std::optional<method_splitting_impl::BlockRefusal> reason;

  bool admitted() const { return !refused.has_value(); }
};

// Every head's `SeedDisposition` in `res`, in block-id order.
std::vector<SeedDisposition> seedDispositions(const SplitResult& res);

// The evaluation records of `res` of kind `kind`, at `fate` if given.
std::vector<method_splitting_impl::CandidateEvaluation> evaluationsOf(
    const SplitResult& res,
    method_splitting_impl::SplitKind kind,
    std::optional<method_splitting_impl::CandidateFate> fate = std::nullopt);

// The net saving the first evaluation phase computed for the first candidate of
// `kind` it evaluated.
std::optional<method_splitting_impl::ClosureNetTerms> firstNetSaving(
    const SplitResult& res,
    method_splitting_impl::SplitKind kind =
        method_splitting_impl::SplitKind::Region);

// The `dex_added` the first evaluation phase charged for the first region
// candidate of a run of `code` under `cfg`. Throws when no region was
// evaluated.
int64_t dexAddedCost(const std::string& code,
                     const method_splitting_impl::Config& cfg);

// The dex code units emission added: the host and every split of `res`, less
// the original host `code_sexpr` (signature `sig`). Both sides are measured
// after DedupBlocks and ReduceGotos, as the dex holds them. Runs that cleanup
// on `res`'s methods in place, so call it last.
int64_t emittedDexDelta(const SplitResult& res,
                        std::string_view sig,
                        std::string_view code_sexpr);

// The region candidates of `res` that were refused when typing their results or
// the plan built from that typing.
size_t typingRefusals(const SplitResult& res);

// The evaluation records of `res`'s switch groups.
std::vector<method_splitting_impl::CandidateEvaluation> fanEvaluations(
    const SplitResult& res);

// The heads discovery passed on to scoring as region closures, in the first
// iteration.
size_t admittedSeeds(const SplitResult& res);

// The partition invariant, asserted after every run. Throws when any part of
// it fails:
// - per kind, the number of candidates a run considered equals the sum of its
//   fate counts;
// - every candidate has one evaluation record, so per kind and fate the
//   records match the counters;
// - with `one_host` (a run over one host), no two records of the first
//   iteration name the same candidate, that is, the same kind and heads.
void expectEveryCandidateHasOneFate(
    const method_splitting_impl::StatsSnapshot& stats,
    const std::vector<method_splitting_impl::CandidateEvaluation>& records,
    bool one_host);

// Which methods of a run `countFieldRefsIn` looks at.
enum class Where { RegionSplits, SuffixSplits, AllSplits };

// `countFieldRefs` summed over the `where` methods of `res`.
size_t countFieldRefsIn(const SplitResult& res,
                        std::string_view marker,
                        Where where);

// Instructions with opcode `op` in `m`, in whichever form its code is in: a
// pass pipeline may have torn the cfg down, and iterating `code->cfg()` then
// silently visits nothing.
size_t countOpcode(DexMethod* m, IROpcode op);

// Whether `m` has an instruction with opcode `op`.
bool hasOpcode(DexMethod* m, IROpcode op);

// `root` plus every method with code that it reaches through calls: a method
// is in the set when a block reachable from the entry of `root`, or of another
// method in the set, invokes it. A split missing from its host's set is dead
// code.
UnorderedSet<const DexMethod*> reachableMethods(DexMethod* root);

// Empty when `m` type-checks; the checker's complaint otherwise. Simplified
// first: a split is a re-rooted deep copy whose unreachable leftovers never
// reach the dex. The checker uses PassManager's constructor rule
// (`relaxed_init_check`): from API 21 on, ART lets a superclass's `<init>`
// initialize a `new-instance`.
std::string typeCheckFailure(DexMethod* m);

// Creates `name` as an app class extending `super`, and returns it. It is in
// no store: pass it in `runSplitter`'s `extra_classes`, which puts it in the
// dex of the method under test. A test type needs both steps. Without a
// `DexClass`, `type::check_cast` answers every subtype question with false;
// with a `DexClass` outside the stores, `RefChecker::check_type` refuses it.
DexClass* defineInStoreClass(std::string_view name,
                             const DexType* super = type::java_lang_Object());

// `typeCheckFailure` after register allocation, which renumbers `m`'s live
// ranges and gives each one register class. Simplifies `m` first, as
// `typeCheckFailure` does.
std::string allocatedTypeCheckFailure(DexMethod* m);

// Construct a class with a single method `bar` from the given IR
// S-expression and signature, run `split_methods_in_stores` on it,
// and return the result by value. `extra_classes` are placed in the SAME dex
// as the generated class (see `defineInStoreClass`).
// A test that builds a class hierarchy with `ClassCreator` must pass it here:
// checks that scan the stores, such as the argument-type `RefChecker`, do not
// see a class that exists only in the global type registry. `before_split`,
// when set, gets the method before the splitter does.
SplitResult runSplitter(
    std::string_view sig,
    std::string_view code_sexpr,
    const method_splitting_impl::Config& cfg = splitterTestConfig(),
    std::string_view class_prefix = "LFoo",
    const std::vector<DexClass*>& extra_classes = {},
    const std::function<void(DexMethod*)>& before_split = {});

// `runSplitter` on the `<clinit>` of a class whose final static fields are
// the fields of `LFinal;` that `code_sexpr` puts.
SplitResult runSplitterOnClassInitializer(
    std::string_view code_sexpr, const method_splitting_impl::Config& cfg);

// What became of the head whose block writes a field named `<marker>_<i>`.
// Returns nullopt when no such head was considered. That is a finding in
// itself, and different from "it was rejected".
//
// Use this rather than scanning all records for a reason: a method routinely
// offers several heads, so an aggregate match can report the reason you wanted
// while the candidate you care about failed for another.
//
// `marker` must match a whole prefix: the field name must continue with `_`
// right after it. `countFieldRefs` matches the same way, for the same reason: a
// substring or bare-prefix match can select a chain the caller did not name.
std::optional<SeedDisposition> dispositionOfSeedWith(const SplitResult& res,
                                                     std::string_view marker);

// Human-readable dump of what became of every head, for failure messages.
std::string describeSeeds(const SplitResult& res);

// Empty when the head carrying `marker` was considered and refused; otherwise a
// message saying what is wrong. Use as
// `EXPECT_EQ(mt::seedRefusalProblem(res, "body"), "")`.
//
// This is the positive control for the many tests whose real assertion is that
// some marker is absent from the splits. On its own such a zero fits both the
// code under test working and the fixture never producing a candidate at all,
// and the second reading is the one that makes a test quietly stop testing
// anything.
//
// Pass `expected` to pin which refusal; omit it to require only that the head
// was not admitted. Pin the reason only where it has been observed: a guessed
// reason turns a passing test red for the wrong reason.
std::string seedRefusalProblem(
    const SplitResult& res,
    std::string_view marker,
    std::optional<method_splitting_impl::CandidateFate> expected =
        std::nullopt);

// Which marker prefixes ended up in which method (host and each split), with
// counts. `describeSeeds` says what discovery decided; this says where the
// code actually went. A test that expects code to be duplicated, evicted or
// moved cannot be diagnosed from the decision alone.
std::string describePlacement(const SplitResult& res,
                              const std::vector<std::string>& markers);

// The outcomes of a run's candidates, for failure messages. `describeSeeds`
// stops at `admitted`; this reports what decides a candidate after discovery:
// the net-saving model, stale continuations, and argument or result types that
// no use accepts.
std::string describeSelection(const SplitResult& res);

// `runSplitter` on a host the baseline profile does not compile, where the net
// saving counts nothing as saved.
SplitResult runSplitterOnUncompiledHost(
    std::string_view sig,
    std::string_view code_sexpr,
    const method_splitting_impl::Config& cfg);

// `runSplitter` on an instance constructor `<init>`. `code_sexpr` starts with
// the receiver's `load-param-object`.
SplitResult runSplitterOnConstructor(std::string_view sig,
                                     std::string_view code_sexpr,
                                     const method_splitting_impl::Config& cfg);

// `runSplitter` with the dex's type-ref ceiling pinned `type_ref_slack` refs
// above the type-refs the dex already holds: `DexState` admits a split only
// while the dex's type-refs stay below that ceiling.
SplitResult runSplitterWithTypeRefSlack(
    std::string_view sig,
    std::string_view code_sexpr,
    const method_splitting_impl::Config& cfg,
    std::string_view class_prefix,
    size_t type_ref_slack);

// `runSplitterWithTypeRefSlack` that also pins the dex's method-ref ceiling
// `method_ref_slack` refs above the method-refs the dex already holds. Unlike
// type-refs, method-refs may reach their ceiling.
SplitResult runSplitterWithRefSlack(std::string_view sig,
                                    std::string_view code_sexpr,
                                    const method_splitting_impl::Config& cfg,
                                    std::string_view class_prefix,
                                    size_t type_ref_slack,
                                    size_t method_ref_slack);

// The field markers a split can reach, in no particular order. This is the
// part of `splitSignature` that discriminates WHERE a split landed.
std::vector<std::string> reachableFieldNames(DexMethod* m);

// The number of `return*` instructions in `m`, whose CFG is built.
size_t countReturns(DexMethod* m);

// The number of `return*` instructions `m` keeps in the dex. Every app config
// that runs `MethodSplittingPass` follows it with `DedupBlocksPass`, then
// `ReduceGotosPass`; this runs both on `m` and counts what is left. Rewrites
// `m`.
size_t countReturnsAfterCleanup(DexMethod* m);

// Structural fingerprint of a run: kind, split name, and the sorted field
// markers each split can reach. Two runs that split the same shape in different
// PLACES differ here even when their split names match.
//
// Two limits a caller must know, because the comparison is only as strong as
// the signature it is given:
//  - a run that produced NO splits has the empty signature, so comparing two
//    such runs is trivially equal. A fixture that can legitimately split
//    nothing must assert that separately; equality here is not evidence.
//  - splits that reach no field markers contribute name-only entries, which is
//    no stronger than comparing split names. Fixtures should
//    carry per-index-distinct markers for the signature to discriminate
//    placement -- built with `sputChain` under a prefix of their own, NOT with
//    the empty prefix, whose names are padding `countFieldRefs` does not
//    count.
std::string splitSignature(const SplitResult& res);

// Same two runs as runTwiceAndCompare, but returns both signatures so a failing
// test can print WHICH split moved instead of just "false". Throws when the
// first run splits nothing.
std::pair<std::string, std::string> runTwiceAndSignatures(
    const std::function<SplitResult(std::string_view class_prefix)>&
        builder_fn);

// Run `runSplitter` twice on equivalent fixtures and assert their
// `splitSignature`s match, so a run that splits the same shape in different
// PLACES is caught and not just one that renames a split. The test passes a
// builder that produces a run for a given class-name prefix, and the two
// prefixes must differ because the DexType registry is process-global.
//
// Returns true on match, false on divergence; the test should EXPECT_TRUE on
// the result with a message naming the suspect determinism subsystems
// (closure ordering, dedup-by-covered, name uniquifier). Use
// `runTwiceAndSignatures` instead when the failure message should say WHICH
// split moved.
bool runTwiceAndCompare(
    const std::function<SplitResult(std::string_view class_prefix)>&
        builder_fn);

// Runs `split_methods_in_stores` `n_instances` times on the SAME stores, each
// with a distinct `name_infix`. This mirrors a pipeline that runs
// MethodSplittingPass three times, where every pass instance re-scans the full
// scope, including methods split by earlier instances. Returns the
// per-instance count of region splits. Every split is asserted to pass
// IRTypeChecker when it is built, so a malformed chained split
// aborts the run. Use it to verify that chained splitting is bounded and safe.
std::vector<size_t> runSplitterChained(
    std::string_view sig,
    std::string_view code_sexpr,
    size_t n_instances,
    const method_splitting_impl::Config& cfg = regionTestConfig());

} // namespace method_splitting_test
