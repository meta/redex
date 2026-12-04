/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Property tests on generated CFGs.
//
// The per-option tests each check one option on one hand-written shape. These
// tests check what they cannot: the shapes nobody thought to write, and the
// places where two options meet. They generate CFGs from a grammar and assert
// properties, not outcomes -- a generated shape has no expected split count.
// The properties must hold under every set of options:
//
//   conservation  no instruction lost
//   type safety   host and every split pass the IRTypeChecker and ART's
//                 integral rules
//   determinism   equivalent inputs produce the same split structure
//   reachability  every split the pass created is called from code the host
//                 can reach
//
// A failure prints the random seed and the shape;
// `generateRandomCfg(specForSeed(N))` reproduces it exactly.
//
// Under a perturbed build (`buck2 test -c redex.perturb_unordered=true`)
// the determinism property becomes a real test of iteration-order independence:
// every hash container draws a fresh salt at construction, so the two runs
// inside one process see different orders.

#include <algorithm>
#include <array>
#include <gtest/gtest.h>
#include <optional>
#include <set>
#include <sstream>
#include <string_view>
#include <tuple>
#include <vector>

#include "ArtTypeCheck.h"
#include "ControlFlow.h"
#include "Debug.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "MethodSplitterRandomCfg.h"
#include "MethodSplitterTestFixture.h"
#include "MethodSplittingConfig.h"
#include "MethodUtil.h"
#include "RedexTest.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

namespace {

// Random seeds are enumerated rather than drawn, so the suite is the same set
// of shapes on every machine and every run. Testing more shapes means raising
// this number, which is a reviewable change; drawing from the clock would make
// a failure unreproducible and the suite flaky.
constexpr uint64_t kSeedCount = 40;

// The option sets these tests run under. Every property is checked against each
// of them, so a new option is tested through its entry in `kLaneCapabilities`
// rather than by duplicating the property tests.
struct NamedConfig {
  std::string name;
  msi::Config config;
};

// The options that get a configuration of their own. Each makes a split, on
// some generated shape, that the run with every option off does not make
// (`MethodSplitterRegionHardeningCapabilityTest`). An option whose shapes the
// generator does not produce yet has no entry.
constexpr auto kLaneCapabilities = std::to_array<std::string_view>({
    "region_cyclic",
    "region_hot_loop_interior",
});

// One configuration per listed option on its own, plus every option off and
// every option at its default. Without all of them, a property that breaks only
// with some option on, or only with it off, would go unnoticed.
constexpr size_t kConfigCount = kLaneCapabilities.size() + 2;

// What the flags and settings of a configuration are, for the distinctness
// check and for failure messages.
std::string describeConfig(const msi::Config& c) {
  std::ostringstream oss;
  oss << mt::describeCapabilities(c)
      << " | max_region_outputs=" << c.max_region_outputs
      << " net_oat_weight=" << c.net_oat_weight
      << " split_clinits=" << c.split_clinits
      << " fix_new_hot_split_registration=" << c.fix_new_hot_split_registration;
  return oss.str();
}

std::vector<NamedConfig> configsUnderTest() {
  std::vector<NamedConfig> out;
  out.push_back({"all_off", mt::allCapabilitiesOff()});
  for (auto name : kLaneCapabilities) {
    out.push_back({"only_" + std::string(name), mt::only({name})});
  }
  // Every option at its C++ default, at test size thresholds.
  out.push_back({"defaults", mt::regionTestConfig()});
  return out;
}

mt::RandomCfgSpec specForSeed(uint64_t seed) {
  mt::RandomCfgSpec spec;
  spec.seed = seed;
  // Depth 2 with 2 statements per body already nests three constructs (e.g. a
  // try inside a switch case inside a loop). Deeper draws grow the body
  // exponentially and buy repetition, not coverage.
  spec.max_depth = 2;
  spec.max_stmts = 2;
  spec.run_code_units = 80;
  // Generate object construction as well: without it, the type-safety
  // property never sees a `new-instance` in a split.
  spec.features.object_construction = true;
  // Construct some objects as constructor inlining leaves them, so that a
  // region can also start or end between a `new-instance` and its superclass's
  // `<init>`.
  spec.features.superclass_init = true;
  // Odd random seeds also carry values across blocks and branch on them.
  // Without these, the only value a region can take or return is the parameter,
  // so typed arguments and results and most return shapes would never run here.
  // With them, most regions have several results, so the even seeds keep
  // testing regions that return little or nothing.
  spec.features.value_pools = seed % 2 == 1;
  spec.features.condition_pools = seed % 2 == 1;
  return spec;
}

std::string describe(const mt::RandomCfg& cfg) {
  std::ostringstream oss;
  oss << "\n  seed:   " << cfg.seed
      << "  (reproduce: generateRandomCfg(specForSeed(" << cfg.seed << ")))"
      << "\n  shape:  " << cfg.shape << "\n  markers: " << cfg.markers.size();
  return oss.str();
}

// Every field name reachable in the host plus every split. This is the
// post-split side of the conservation check.
std::vector<std::string> allReachableMarkers(const mt::SplitResult& res) {
  std::vector<std::string> got = mt::reachableFieldNames(res.main_method);
  for (auto* m : res.region_splits) {
    auto names = mt::reachableFieldNames(m);
    got.insert(got.end(), names.begin(), names.end());
  }
  for (auto* m : res.suffix_splits) {
    auto names = mt::reachableFieldNames(m);
    got.insert(got.end(), names.begin(), names.end());
  }
  return got;
}

// Which markers went missing or got duplicated, and where they live now. A
// bare count says conservation broke; this says what broke it, which is the
// difference between a reproducible bug report and a re-investigation.
std::string locateDiscrepancies(const mt::SplitResult& res,
                                const std::vector<std::string>& want) {
  std::vector<std::pair<DexMethod*, std::string>> methods{
      {res.main_method, "host"}};
  for (auto* m : res.region_splits) {
    methods.emplace_back(m, "region-split");
  }
  for (auto* m : res.suffix_splits) {
    methods.emplace_back(m, "suffix-split");
  }
  UnorderedMap<std::string, std::vector<std::string>> where;
  for (auto& [m, kind] : methods) {
    for (const auto& n : mt::reachableFieldNames(m)) {
      where[n].push_back(kind + " " + m->get_name()->str());
    }
  }
  std::ostringstream oss;
  size_t missing = 0;
  size_t duplicated = 0;
  std::ostringstream detail;
  for (const auto& n : want) {
    auto it = where.find(n);
    size_t count = it == where.end() ? 0 : it->second.size();
    if (count == 1) {
      continue;
    }
    (count == 0 ? missing : duplicated)++;
    // Cap the detail: a whole duplicated body is hundreds of markers saying
    // the same thing, and the first few name the methods involved.
    if (missing + duplicated <= 5) {
      detail << "\n    " << n << ": ";
      if (count == 0) {
        detail << "MISSING";
      } else {
        for (const auto& w : it->second) {
          detail << "[" << w << "] ";
        }
      }
    }
  }
  oss << "\n  missing: " << missing << "  duplicated: " << duplicated
      << detail.str();
  return oss.str();
}

void expectTypeChecks(DexMethod* m,
                      const mt::RandomCfg& cfg,
                      const std::string& capability = "") {
  // `typeCheckFailure` checks the form written to the dex: a suffix split
  // keeps the host's earlier blocks, unreachable, until linearization drops
  // them.
  EXPECT_EQ(mt::typeCheckFailure(m), "")
      << "IRTypeChecker rejected " << show(m) << describe(cfg) << capability;
}

// (random seed, index of the option set).
using HardeningParam = std::tuple<uint64_t, size_t>;

// The configuration at `index` of `configsUnderTest()`.
const NamedConfig& configAt(size_t index) {
  static const std::vector<NamedConfig> configs = configsUnderTest();
  // `kConfigCount` drives the instantiations; a count past the end of the list
  // would be undefined behavior, so check it with a message that says so.
  always_assert_log(index < configs.size(),
                    "kConfigCount (%zu) exceeds configsUnderTest() (%zu)",
                    (size_t)kConfigCount, configs.size());
  return configs[index];
}

class MethodSplitterRegionHardeningTest
    : public RedexTest,
      public ::testing::WithParamInterface<HardeningParam> {
 protected:
  uint64_t seed() const { return std::get<0>(GetParam()); }
  const NamedConfig& named() const { return configAt(std::get<1>(GetParam())); }
  std::string capability() const {
    return std::string("\n  flags:  ") + named().name + " (" +
           describeConfig(named().config) + ")";
  }
};

class MethodSplitterRegionHardeningCoverageTest : public RedexTest {};

// The tests that guard against vacuous passes search the random seeds once per
// configuration or per option. Each search is its own test, so a slow build,
// such as one with sanitizers, gives each search its own time limit. The
// parameter is the index of the configuration in `configsUnderTest()`, or of
// the option in `kLaneCapabilities`.
class MethodSplitterRegionHardeningRowTest
    : public RedexTest,
      public ::testing::WithParamInterface<size_t> {};
class MethodSplitterRegionHardeningCapabilityTest
    : public RedexTest,
      public ::testing::WithParamInterface<size_t> {};

} // namespace

// Conservation. Every generated write stores to a uniquely named field, so
// the check can tell exactly which writes are still reachable.
//
// This is the property that catches the worst class of splitter bug: code that
// quietly stops executing. A count can miss it: one marker duplicated while
// another is dropped keeps the count but changes the set of names.
//
// The expected set is what the input reaches, not everything generated. This
// is defensive: code that never runs, such as a handler whose `try` body
// cannot throw, may be lost without losing an instruction, though every `try`
// body this generator emits holds a write that may throw.
TEST_P(MethodSplitterRegionHardeningTest, NoInstructionIsLost) {
  auto cfg = mt::generateRandomCfg(specForSeed(seed()));
  std::vector<std::string> expected;
  auto res = mt::runSplitter(
      "(I)V", cfg.code, named().config, "LFoo", mt::randomCfgClasses(),
      [&](DexMethod* m) { expected = mt::reachableFieldNames(m); });

  UnorderedSet<std::string> present;
  insert_unordered_iterable(present, allReachableMarkers(res));
  std::vector<std::string> lost;
  for (const auto& n : expected) {
    if (!present.contains(n)) {
      lost.push_back(n);
    }
  }
  EXPECT_TRUE(lost.empty())
      << lost.size() << " of " << expected.size()
      << " instructions the input reaches are reachable in neither the host "
         "nor any split, so that code no longer runs"
      << describe(cfg) << capability() << locateDiscrepancies(res, expected);
}

// Type safety. The pass type-checks every split it emits, but not the host it
// rewrote. Check the host and every split here. `IRTypeChecker` treats every
// integral type alike; `runSplitter` checks the host and every split against
// ART's integral rules.
TEST_P(MethodSplitterRegionHardeningTest, HostAndSplitsTypeCheck) {
  auto cfg = mt::generateRandomCfg(specForSeed(seed()));
  auto res = mt::runSplitter("(I)V", cfg.code, named().config, "LFoo",
                             mt::randomCfgClasses());

  expectTypeChecks(res.main_method, cfg, capability());
  for (auto* m : res.region_splits) {
    expectTypeChecks(m, cfg, capability());
  }
  for (auto* m : res.suffix_splits) {
    expectTypeChecks(m, cfg, capability());
  }
}

// Determinism. Redex must be byte-reproducible, and the usual way that breaks
// is a decision taken in hash-container iteration order. Two runs on equivalent
// input must place the same code in the same splits.
TEST_P(MethodSplitterRegionHardeningTest, SplitStructureIsDeterministic) {
  auto cfg = mt::generateRandomCfg(specForSeed(seed()));
  // Distinct class prefixes because the DexType registry is process-global; the
  // bodies are identical, which is what the comparison is about.
  auto first = mt::runSplitter("(I)V", cfg.code, named().config, "LHardenA",
                               mt::randomCfgClasses());
  auto second = mt::runSplitter("(I)V", cfg.code, named().config, "LHardenB",
                                mt::randomCfgClasses());
  EXPECT_EQ(mt::splitSignature(first), mt::splitSignature(second))
      << "two runs on the same shape split it differently. Suspects: closure "
         "ordering, dedup-by-covered, the name uniquifier -- anywhere a "
         "decision reads an unordered container's iteration order."
      << describe(cfg) << capability();
}

// Every split the pass created is called from code the host can reach. A
// split nothing reachable calls is dead code: the cold code it took out of the
// host no longer runs. The conservation and type-safety tests still pass on
// such a host.
TEST_P(MethodSplitterRegionHardeningTest, EverySplitIsReachableFromTheHost) {
  auto cfg = mt::generateRandomCfg(specForSeed(seed()));
  auto res = mt::runSplitter("(I)V", cfg.code, named().config, "LReach",
                             mt::randomCfgClasses());
  auto reachable = mt::reachableMethods(res.main_method);
  for (const auto* splits : {&res.region_splits, &res.suffix_splits}) {
    for (auto* m : *splits) {
      EXPECT_TRUE(reachable.contains(m))
          << "nothing the host can reach calls " << show(m) << describe(cfg)
          << capability();
    }
  }
}

// Two random-CFG seeds beyond `kSeedCount`. With every option at its default,
// each has a region inside a hot loop whose integral result goes into a
// register that a reference parameter of the same split takes on the next
// iteration. Kept here so the shape stays tested without raising `kSeedCount`.
TEST_F(MethodSplitterRegionHardeningCoverageTest, PinnedSeedsTypeCheck) {
  auto defaults = configsUnderTest().back().config;
  for (uint64_t seed : {uint64_t{245}, uint64_t{1827}}) {
    SCOPED_TRACE(seed);
    auto cfg = mt::generateRandomCfg(specForSeed(seed));
    auto res = mt::runSplitter("(I)V", cfg.code, defaults, "LFoo",
                               mt::randomCfgClasses());
    // The random seed still reaches the typing of the region's results and has
    // a result it refuses. The recorded outcome does not say which result or
    // why; for these seeds it is the integral result that also reaches a
    // reference parameter.
    EXPECT_GE(
        res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutUntypable],
        1u)
        << describe(cfg);
    expectTypeChecks(res.main_method, cfg);
    for (auto* m : res.region_splits) {
      expectTypeChecks(m, cfg);
    }
    for (auto* m : res.suffix_splits) {
      expectTypeChecks(m, cfg);
    }
  }
}

INSTANTIATE_TEST_SUITE_P(
    Seeds,
    MethodSplitterRegionHardeningTest,
    ::testing::Combine(::testing::Range(uint64_t{0}, kSeedCount),
                       ::testing::Range(size_t{0}, kConfigCount)));

// The generator gives every block a source block, so each block has the
// hotness the generator drew for it. Region discovery reads a block without
// one as cold, so a missing source block would silently make hot code cold.
TEST_F(MethodSplitterRegionHardeningCoverageTest,
       EveryGeneratedBlockHasASourceBlock) {
  for (uint64_t seed = 0; seed < kSeedCount; ++seed) {
    auto generated = mt::generateRandomCfg(specForSeed(seed));
    auto code = assembler::ircode_from_string(generated.code);
    code->build_cfg();
    for (const auto* block : code->cfg().blocks()) {
      EXPECT_NE(source_blocks::get_first_source_block(block), nullptr)
          << "block B" << block->id() << " has no source block"
          << describe(generated);
    }
  }
}

// Every generated method passes `IRTypeChecker` and the model of ART's
// verifier in `ArtTypeCheck.h`. `runSplitter` judges the splitter's output by
// that model only when the model accepts the input, so a rejected generated
// method would leave its splits unjudged rather than fail. The generator
// initializes each object on every path before any other use of it.
TEST_F(MethodSplitterRegionHardeningCoverageTest,
       EveryGeneratedMethodTypeChecks) {
  mt::randomCfgClasses();
  for (uint64_t seed = 0; seed < kSeedCount; ++seed) {
    auto generated = mt::generateRandomCfg(specForSeed(seed));
    auto* m = assembler::method_from_string(
        "(method (public static) \"LGenerated;.bar" + std::to_string(seed) +
        ":(I)V\"\n" + generated.code + ")");
    m->get_code()->build_cfg();
    EXPECT_EQ(mt::describeArtTypeViolations({m}), "") << describe(generated);
    EXPECT_EQ(mt::typeCheckFailure(m), "") << describe(generated);
  }
}

namespace {

// The forms in which `code` constructs an object as constructor inlining
// leaves it: a `new-instance` of a class whose object the `<init>` of a
// superclass initializes.
struct SuperclassInitForms {
  // The `<init>` follows the `new-instance` with no branch between them.
  bool adjacent{false};
  // A branch lies between them.
  bool across_branch{false};
  // The `new-instance` lies in a `try` range.
  bool in_try{false};
};

SuperclassInitForms superclassInitForms(const IRCode& code) {
  struct Uninitialized {
    const DexType* type;
    bool in_try;
    bool branched{false};
  };
  // Generated code writes each object register only at its `new-instance` and
  // reads it only at its `<init>` and later, so a walk in emission order
  // pairs them.
  UnorderedMap<reg_t, Uninitialized> uninitialized;
  std::optional<Uninitialized> allocated;
  bool in_try = false;
  SuperclassInitForms forms;
  for (const auto& mie : code) {
    if (mie.type == MFLOW_TRY) {
      in_try = mie.tentry->type == TRY_START;
      continue;
    }
    if (mie.type != MFLOW_OPCODE) {
      continue;
    }
    const auto* insn = mie.insn;
    const auto op = insn->opcode();
    if (op == OPCODE_NEW_INSTANCE) {
      allocated = Uninitialized{.type = insn->get_type(), .in_try = in_try};
      continue;
    }
    if (op == IOPCODE_MOVE_RESULT_PSEUDO_OBJECT && allocated) {
      uninitialized.erase(insn->dest());
      uninitialized.emplace(insn->dest(), *allocated);
      allocated.reset();
      continue;
    }
    if (opcode::is_a_conditional_branch(op)) {
      for (auto& [reg, u] : UnorderedIterable(uninitialized)) {
        u.branched = true;
      }
      continue;
    }
    if (op == OPCODE_INVOKE_DIRECT && method::is_init(insn->get_method())) {
      auto it = uninitialized.find(insn->src(0));
      if (it != uninitialized.end()) {
        const auto* init_class = insn->get_method()->get_class();
        if (init_class != it->second.type &&
            type::is_subclass(init_class, it->second.type)) {
          (it->second.branched ? forms.across_branch : forms.adjacent) = true;
          forms.in_try |= it->second.in_try;
        }
        uninitialized.erase(it);
      }
      continue;
    }
    if (insn->has_dest()) {
      uninitialized.erase(insn->dest());
    }
  }
  return forms;
}

} // namespace

// The generator produces construction as constructor inlining leaves it, in
// each form a region boundary can cut: with the superclass's `<init>` right
// after the `new-instance`, with a branch between them, and inside a `try`.
TEST_F(MethodSplitterRegionHardeningCoverageTest,
       SomeGeneratedMethodsInitializeAnObjectWithASuperclassInit) {
  mt::randomCfgClasses();
  size_t adjacent = 0;
  size_t across_branch = 0;
  size_t in_try = 0;
  for (uint64_t seed = 0; seed < kSeedCount; ++seed) {
    auto generated = mt::generateRandomCfg(specForSeed(seed));
    auto code = assembler::ircode_from_string(generated.code);
    const auto forms = superclassInitForms(*code);
    adjacent += forms.adjacent ? 1 : 0;
    across_branch += forms.across_branch ? 1 : 0;
    in_try += forms.in_try ? 1 : 0;
  }
  EXPECT_GT(adjacent, 0u);
  EXPECT_GT(across_branch, 0u);
  EXPECT_GT(in_try, 0u);
}

// Two identical configurations run the same properties twice and test nothing
// more, which is how a configuration stops testing what its name says without
// any test failing.
TEST_F(MethodSplitterRegionHardeningCoverageTest, RowsAreDistinct) {
  auto configs = configsUnderTest();
  ASSERT_EQ(configs.size(), kConfigCount)
      << "a capability set was added to configsUnderTest() without updating "
         "kConfigCount, so the properties never ran under it";
  for (size_t i = 0; i < configs.size(); ++i) {
    for (size_t j = i + 1; j < configs.size(); ++j) {
      EXPECT_NE(describeConfig(configs[i].config),
                describeConfig(configs[j].config))
          << "'" << configs[i].name << "' and '" << configs[j].name
          << "' are the same configuration";
    }
  }
}

// Guard against vacuous passes. Every property above is satisfied by a splitter
// that does nothing at all, so one test must fail if the generated shapes never
// reach the code under test. It asserts only that some random seed makes a
// region split under each configuration, not which seed and not how many
// splits, so it stops at the first seed that does. The parameterized tests
// above already run the splitter on every seed under every configuration.
TEST_P(MethodSplitterRegionHardeningRowTest, SomeGeneratedShapesSplit) {
  const auto& nc = configAt(GetParam());
  bool some_seed_splits = false;
  for (uint64_t seed = 0; seed < kSeedCount && !some_seed_splits; ++seed) {
    auto cfg = mt::generateRandomCfg(specForSeed(seed));
    auto res = mt::runSplitter("(I)V", cfg.code, nc.config, "LFoo",
                               mt::randomCfgClasses());
    some_seed_splits = !res.region_splits.empty();
  }
  EXPECT_TRUE(some_seed_splits)
      << "none of " << kSeedCount
      << " generated shapes produced a region split under '" << nc.name
      << "', so the properties above hold vacuously";
}

INSTANTIATE_TEST_SUITE_P(Rows,
                         MethodSplitterRegionHardeningRowTest,
                         ::testing::Range(size_t{0}, kConfigCount),
                         [](const ::testing::TestParamInfo<size_t>& info) {
                           return configAt(info.param).name;
                         });

// Each option's configuration makes, on some generated shape, a split the run
// with every option off does not make. One that never does exercises nothing
// the all-off run does not, and its properties hold of the option only
// vacuously.
TEST_P(MethodSplitterRegionHardeningCapabilityTest, SplitsBeyondAllOff) {
  const auto name = kLaneCapabilities[GetParam()];
  // A region split is told by the markers it holds, not by its name or
  // index, which shift when another split comes or goes.
  auto region_marker_sets = [](const mt::SplitResult& res) {
    std::set<std::vector<std::string>> sets;
    for (auto* split : res.region_splits) {
      auto names = mt::reachableFieldNames(split);
      std::sort(names.begin(), names.end());
      sets.insert(std::move(names));
    }
    return sets;
  };
  bool beyond = false;
  for (uint64_t seed = 0; seed < kSeedCount && !beyond; ++seed) {
    auto cfg = mt::generateRandomCfg(specForSeed(seed));
    const auto off = region_marker_sets(
        mt::runSplitter("(I)V", cfg.code, mt::allCapabilitiesOff(), "LOff",
                        mt::randomCfgClasses()));
    const auto on = region_marker_sets(mt::runSplitter(
        "(I)V", cfg.code, mt::only({name}), "LOn", mt::randomCfgClasses()));
    beyond = std::any_of(on.begin(), on.end(),
                         [&](const auto& set) { return !off.contains(set); });
  }
  EXPECT_TRUE(beyond) << "only_" << name << " makes no split on any of "
                      << kSeedCount
                      << " generated shapes that all_off does not make";
}

INSTANTIATE_TEST_SUITE_P(Capabilities,
                         MethodSplitterRegionHardeningCapabilityTest,
                         ::testing::Range(size_t{0}, kLaneCapabilities.size()),
                         [](const ::testing::TestParamInfo<size_t>& info) {
                           return std::string(kLaneCapabilities[info.param]);
                         });
// An option gets a configuration only once the generator produces a shape that
// only it splits, so the list may be empty.
GTEST_ALLOW_UNINSTANTIATED_PARAMETERIZED_TEST(
    MethodSplitterRegionHardeningCapabilityTest);
