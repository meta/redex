/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "MethodSplitterTestFixture.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <limits>
#include <set>
#include <sstream>
#include <tuple>
#include <utility>

#include "ArtTypeCheck.h"
#include "ControlFlow.h"
#include "Creators.h"
#include "Debug.h"
#include "DedupBlocks.h"
#include "DeterministicContainers.h"
#include "DexAccess.h"
#include "DexLimits.h"
#include "DexStore.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IRTypeChecker.h"
#include "MethodSplitter.h"
#include "MethodSplittingTestUtil.h"
#include "ReduceGotos.h"
#include "RegisterAllocation.h"
#include "Show.h"
#include "SplitNetSaving.h"

namespace method_splitting_test {

namespace {

std::atomic<size_t> g_class_counter{0};

std::pair<DexClass*, DexMethod*> make_test_class(
    std::string_view sig,
    std::string_view code_str,
    std::string_view name_prefix,
    std::string_view method_name = "bar") {
  size_t c = g_class_counter.fetch_add(1);
  std::string name = std::string(name_prefix) + std::to_string(c) + ";";
  ClassCreator cc{DexType::make_type(name)};
  cc.set_super(type::java_lang_Object());
  auto code = assembler::ircode_from_string(std::string(code_str));
  redex_assert(code != nullptr);
  auto* m = DexMethod::make_method(name + "." + std::string(method_name) + ":" +
                                   std::string(sig))
                ->make_concrete(
                    method_name == "<clinit>" ? ACC_STATIC | ACC_CONSTRUCTOR
                    : method_name == "<init>" ? ACC_PUBLIC | ACC_CONSTRUCTOR
                                              : ACC_PUBLIC | ACC_STATIC,
                    std::move(code),
                    /* is_virtual */ false);
  m->set_deobfuscated_name(show(m));
  m->get_code()->build_cfg();
  cc.add_method(m);
  return {cc.create(), m};
}

} // namespace

std::string nonMergeableRejoin() {
  // A rejoin block whose only instruction is a `return` is absorbed into its
  // sole cold predecessor by `normalize_cfg_for_splitting`, which silently
  // destroys the shape these fixtures are built to exercise. Any non-terminator
  // instruction in the block prevents that; `add-int v0 v0 v0` is two code
  // units and has no operands beyond v0, so it perturbs nothing else.
  return "(add-int v0 v0 v0)";
}

std::string sputChain(size_t n_instrs,
                      std::string_view field_prefix,
                      std::string_view reg) {
  std::ostringstream oss;
  for (size_t i = 0; i < n_instrs; ++i) {
    oss << "(sput " << reg << " \"LFoo;." << field_prefix << "_" << i
        << ":I\")\n";
  }
  return oss.str();
}

std::string sizedChain(size_t code_units,
                       std::string_view field_prefix,
                       std::string_view reg) {
  size_t n = (code_units + kSputCodeUnits - 1) / kSputCodeUnits;
  return sputChain(n, field_prefix, reg);
}

std::string hotContinuation(size_t code_units, std::string_view reg) {
  return sizedChain(code_units, "cont", reg);
}

size_t measureCodeUnits(std::string_view body_sexpr) {
  auto measure = [](const std::string& body) {
    std::ostringstream oss;
    oss << "(\n  (load-param v0)\n" << body << "  (return-void)\n)\n";
    auto code = assembler::ircode_from_string(oss.str());
    redex_assert(code != nullptr);
    code->build_cfg();
    size_t total = 0;
    for (auto* b : code->cfg().blocks()) {
      total += b->estimate_code_units();
    }
    return total;
  };
  // Subtract the wrapper so the number is the body's size, which is what every
  // floor in the splitter is compared against.
  return measure(std::string(body_sexpr)) - measure("");
}

std::string hotColdHotCfg(std::string_view cold_body, std::string_view sig) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:" << sig << "\" 0 " << kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:" << sig << "\" 1 " << kColdWeights << ")\n"
      << cold_body << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:" << sig << "\" 2 " << kHotWeights << ")\n"
      << "  " << nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

std::string multiBlockHammockCfg(std::string_view body_a,
                                 std::string_view body_b,
                                 std::string_view body_c) {
  // hot -> cold_a -> branch -> (cold_b | cold_c) -> rejoin
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << kColdWeights << ")\n"
      << body_a << "  (if-eqz v0 :cold_c)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << kColdWeights << ")\n"
      << body_b << "  (goto :rejoin)\n"
      << "  (:cold_c)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << kColdWeights << ")\n"
      << body_c << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << kHotWeights << ")\n"
      << "  " << nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

// See the header: only instructions reachable from the entry count, and the
// marker must be a chain's whole prefix.
size_t countFieldRefs(DexMethod* m, std::string_view marker) {
  auto* code = m->get_code();
  if (code == nullptr) {
    return 0;
  }
  always_assert(code->cfg_built());
  auto& cfg = code->cfg();
  UnorderedSet<cfg::Block*> seen;
  std::vector<cfg::Block*> work{cfg.entry_block()};
  seen.insert(cfg.entry_block());
  size_t n = 0;
  while (!work.empty()) {
    auto* b = work.back();
    work.pop_back();
    for (auto& mie : ir_list::InstructionIterable(b)) {
      auto* insn = mie.insn;
      if (!insn->has_field()) {
        continue;
      }
      // The name must continue with `_` after the marker: `starts_with` alone
      // would let `bd` count `bd1_*` through `bd4_*`.
      const auto& name = insn->get_field()->get_name()->str();
      if (name.size() > marker.size() && name.starts_with(marker) &&
          name[marker.size()] == '_') {
        n++;
      }
    }
    for (auto* e : b->succs()) {
      if (seen.insert(e->target()).second) {
        work.push_back(e->target());
      }
    }
  }
  return n;
}

method_splitting_impl::Config splitterTestConfig() {
  method_splitting_impl::Config c;
  c.min_original_size = 1;
  c.min_original_size_hot_method = 1;
  c.min_original_size_too_large_for_inlining = 1;
  c.min_hot_cold_split_size = 4;
  c.min_hot_split_size = 4;
  c.min_cold_split_size = 4;
  c.min_suffix_sub_floor_split_size = 4;
  c.split_block_size = 100000;
  c.max_overhead_ratio = 0.5;
  c.max_hot_overhead_ratio = 0.5;
  c.max_huge_overhead_ratio = 0.5;
  c.max_iteration = 1;
  c.cost_split_method = 1;
  return c;
}

method_splitting_impl::Config regionTestConfig() {
  auto c = splitterTestConfig();
  c.enable_region_splitting = true;
  c.min_region_evicted_code_units = 3;
  c.min_region_remaining_code_units = 3;
  return c;
}

method_splitting_impl::Config withoutSuffixSplits(
    method_splitting_impl::Config c) {
  c.min_hot_split_size = std::numeric_limits<uint64_t>::max();
  c.min_hot_cold_split_size = std::numeric_limits<uint64_t>::max();
  c.min_cold_split_size = std::numeric_limits<uint64_t>::max();
  c.min_suffix_sub_floor_split_size = std::numeric_limits<uint64_t>::max();
  return c;
}

const Capability& capability(std::string_view name) {
  for (const auto& cap : kCapabilities) {
    if (cap.name == name) {
      return cap;
    }
  }
  always_assert_log(false, "no region capability named %s",
                    std::string(name).c_str());
  not_reached();
}

namespace {

void switch_on(method_splitting_impl::Config& c, std::string_view name) {
  const auto& cap = capability(name);
  cap.set(c, true);
  for (auto required : cap.required) {
    switch_on(c, required);
  }
}

void switch_off(method_splitting_impl::Config& c, std::string_view name) {
  capability(name).set(c, false);
  for (const auto& cap : kCapabilities) {
    if (std::find(cap.required.begin(), cap.required.end(), name) !=
        cap.required.end()) {
      switch_off(c, cap.name);
    }
  }
}

} // namespace

method_splitting_impl::Config allCapabilitiesOff() {
  auto c = regionTestConfig();
  for (const auto& cap : kCapabilities) {
    cap.set(c, false);
  }
  return c;
}

method_splitting_impl::Config only(
    std::initializer_list<std::string_view> names) {
  auto c = allCapabilitiesOff();
  for (auto name : names) {
    switch_on(c, name);
  }
  return c;
}

method_splitting_impl::Config without(
    std::initializer_list<std::string_view> names) {
  return without({}, names);
}

method_splitting_impl::Config without(
    std::span<const std::string_view> group,
    std::initializer_list<std::string_view> names) {
  auto c = regionTestConfig();
  for (auto name : group) {
    switch_off(c, name);
  }
  for (auto name : names) {
    switch_off(c, name);
  }
  return c;
}

std::string describeCapabilities(const method_splitting_impl::Config& c) {
  std::ostringstream oss;
  oss << "on:";
  for (const auto& cap : kCapabilities) {
    if (cap.is_on(c)) {
      oss << " " << cap.name;
    }
  }
  return oss.str();
}

DexClass* defineInStoreClass(std::string_view name, const DexType* super) {
  ClassCreator cc{DexType::make_type(std::string(name))};
  cc.set_super(const_cast<DexType*>(super));
  return cc.create();
}

namespace {

SplitResult run_splitter(
    std::string_view sig,
    std::string_view code_sexpr,
    const method_splitting_impl::Config& cfg,
    std::string_view class_prefix,
    const std::vector<DexClass*>& extra_classes,
    const std::function<void(DexMethod*)>& before_split,
    bool host_compiled,
    std::string_view method_name = "bar",
    std::optional<size_t> type_ref_slack = std::nullopt,
    std::optional<size_t> method_ref_slack = std::nullopt) {
  cfg.validate();
  auto [cls, m] = make_test_class(sig, code_sexpr, class_prefix, method_name);
  if (before_split) {
    before_split(m);
  }
  DexStoresVector stores;
  stores.emplace_back("test_store");
  // One dex holding the method under test AND every extra class, so
  // `XStoreRefs::illegal_ref` sees them as same-store rather than foreign.
  DexClasses dex{cls};
  dex.insert(dex.end(), extra_classes.begin(), extra_classes.end());
  stores.front().get_dexen().push_back(std::move(dex));
  method_splitting_impl::Stats stats;
  method_splitting_impl::EvaluationLog evaluations;
  stats.evaluations = &evaluations;
  // Snapshot which field markers live in which block BEFORE splitting, so a
  // test can name the candidate it cares about by marker rather than by block
  // id. After the run the host CFG has been rewritten and the mapping is gone.
  UnorderedMap<cfg::BlockId, std::vector<std::string>> block_markers;
  {
    auto& src_cfg = m->get_code()->cfg();
    for (auto* b : src_cfg.blocks()) {
      std::vector<std::string> marks;
      for (const auto& mie : InstructionIterable(b)) {
        auto* insn = mie.insn;
        if (insn->has_field()) {
          marks.push_back(insn->get_field()->str_copy());
        }
      }
      if (!marks.empty()) {
        block_markers.emplace(b->id(), std::move(marks));
      }
    }
  }
  // Mark the host as compiled from the baseline profile (production reads
  // this from the profile), so that the net saving counts the cold code a
  // split takes out of it. Splitting shrinks the OAT only by taking cold code
  // out of an ahead-of-time-compiled method, and on an uncompiled host no
  // suffix is net-evaluated. A test can ask for an uncompiled host instead.
  // On an uncompiled host, every region candidate is refused at scoring
  // (`scoring_host_uncompiled`) before it is typed or evaluated.
  InsertOnlyConcurrentSet<const DexMethod*> hot_methods;
  if (host_compiled) {
    hot_methods.insert(m);
  }
  // `DexState` caps the dex's type-refs below `get_max_type_refs(min_sdk) -
  // reserved_trefs`. Reserving all but `type_ref_slack` refs above what the
  // dex already holds puts that cap where the test wants it.
  size_t reserved_trefs = 0;
  if (type_ref_slack) {
    UnorderedSet<const DexType*> type_refs;
    for (auto* c : stores.front().get_dexen().front()) {
      c->gather_types(type_refs);
    }
    reserved_trefs = get_max_type_refs(/* min_sdk */ 0) -
                     (type_refs.size() + *type_ref_slack);
  }
  // Method-refs may reach their ceiling, so reserving all but
  // `method_ref_slack` above the dex's method-refs leaves room for exactly that
  // many more.
  size_t reserved_mrefs = 0;
  if (method_ref_slack) {
    UnorderedSet<DexMethodRef*> method_refs;
    for (auto* c : stores.front().get_dexen().front()) {
      c->gather_methods(method_refs);
    }
    reserved_mrefs = kMaxMethodRefs - (method_refs.size() + *method_ref_slack);
  }
  // A null `min_sdk_api` leaves every EXTERNAL type failing the loadability
  // check, which is the conservative default the harness wants.
  auto env = method_splitting_test::split_environment(
      stores, /* normal_primary_dex */ false, /* min_sdk */ 0, reserved_mrefs,
      reserved_trefs);
  const ArtTypeCheckOfOutput art_check({m});
  method_splitting_impl::split_methods_in_stores(stores, env, cfg, &stats,
                                                 /* name_infix */ "",
                                                 &hot_methods);
  SplitResult res;
  res.main_method = m;
  res.block_markers = std::move(block_markers);
  for (const auto& [out, kind] : stats.added_methods) {
    if (kind == method_splitting_impl::SplitKind::Region) {
      res.region_splits.push_back(out);
    } else {
      res.suffix_splits.push_back(out);
    }
  }
  std::vector<DexMethod*> output{m};
  output.insert(output.end(), res.region_splits.begin(),
                res.region_splits.end());
  output.insert(output.end(), res.suffix_splits.begin(),
                res.suffix_splits.end());
  const auto rejected = art_check.violations(output);
  always_assert_log(rejected.empty(),
                    "ART rejects what the splitter emitted from %s:\n%s",
                    std::string(code_sexpr).c_str(), rejected.c_str());
  res.stats = stats.snapshot();
  res.evaluations = evaluations.records();
  expectEveryCandidateHasOneFate(res.stats, res.evaluations,
                                 /* one_host */ true);
  return res;
}

} // namespace

SplitResult runSplitterOnClassInitializer(
    std::string_view code_sexpr, const method_splitting_impl::Config& cfg) {
  // Every `sput` to a field of `LFinal;` is pointed at a final static field of
  // the same name declared on the class being initialized.
  auto finalize = [](DexMethod* m) {
    auto* cls = type_class(m->get_class());
    for (auto& mie : cfg::InstructionIterable(m->get_code()->cfg())) {
      auto* insn = mie.insn;
      if (!opcode::is_an_sput(insn->opcode()) ||
          insn->get_field()->get_class()->str() != "LFinal;") {
        continue;
      }
      auto* ref = DexField::make_field(m->get_class(),
                                       insn->get_field()->get_name(),
                                       insn->get_field()->get_type());
      if (ref->as_def() == nullptr) {
        auto* f = ref->make_concrete(ACC_STATIC | ACC_FINAL);
        cls->add_field(f);
      }
      insn->set_field(ref);
    }
  };
  return run_splitter("()V", code_sexpr, cfg, "LInit", {}, finalize,
                      /*host_compiled=*/true, "<clinit>");
}

SplitResult runSplitter(std::string_view sig,
                        std::string_view code_sexpr,
                        const method_splitting_impl::Config& cfg,
                        std::string_view class_prefix,
                        const std::vector<DexClass*>& extra_classes,
                        const std::function<void(DexMethod*)>& before_split) {
  return run_splitter(sig, code_sexpr, cfg, class_prefix, extra_classes,
                      before_split,
                      /*host_compiled=*/true);
}

SplitResult runSplitterOnUncompiledHost(
    std::string_view sig,
    std::string_view code_sexpr,
    const method_splitting_impl::Config& cfg) {
  return run_splitter(sig, code_sexpr, cfg, "LFoo", {}, {},
                      /*host_compiled=*/false);
}

SplitResult runSplitterOnConstructor(std::string_view sig,
                                     std::string_view code_sexpr,
                                     const method_splitting_impl::Config& cfg) {
  return run_splitter(sig, code_sexpr, cfg, "LCtor", {}, {},
                      /*host_compiled=*/true, "<init>");
}

SplitResult runSplitterWithRefSlack(std::string_view sig,
                                    std::string_view code_sexpr,
                                    const method_splitting_impl::Config& cfg,
                                    std::string_view class_prefix,
                                    size_t type_ref_slack,
                                    size_t method_ref_slack) {
  return run_splitter(sig, code_sexpr, cfg, class_prefix, {}, {},
                      /*host_compiled=*/true, "bar", type_ref_slack,
                      method_ref_slack);
}

SplitResult runSplitterWithTypeRefSlack(
    std::string_view sig,
    std::string_view code_sexpr,
    const method_splitting_impl::Config& cfg,
    std::string_view class_prefix,
    size_t type_ref_slack) {
  return run_splitter(sig, code_sexpr, cfg, class_prefix, {}, {},
                      /*host_compiled=*/true, "bar", type_ref_slack);
}

size_t countOpcode(DexMethod* m, IROpcode op) {
  auto* code = m->get_code();
  if (code == nullptr) {
    return 0;
  }
  size_t n = 0;
  auto count = [&](const IRInstruction* insn) {
    n += insn->opcode() == op ? 1 : 0;
  };
  if (code->cfg_built()) {
    for (const auto& mie : cfg::InstructionIterable(code->cfg())) {
      count(mie.insn);
    }
  } else {
    for (const auto& mie : ir_list::InstructionIterable(*code)) {
      count(mie.insn);
    }
  }
  return n;
}

bool hasOpcode(DexMethod* m, IROpcode op) { return countOpcode(m, op) > 0; }

UnorderedSet<const DexMethod*> reachableMethods(DexMethod* root) {
  UnorderedSet<const DexMethod*> reached{root};
  std::vector<DexMethod*> methods{root};
  while (!methods.empty()) {
    auto& cfg = methods.back()->get_code()->cfg();
    methods.pop_back();
    UnorderedSet<cfg::Block*> seen{cfg.entry_block()};
    std::vector<cfg::Block*> work{cfg.entry_block()};
    while (!work.empty()) {
      auto* b = work.back();
      work.pop_back();
      for (const auto& mie : ir_list::InstructionIterable(b)) {
        if (!mie.insn->has_method()) {
          continue;
        }
        auto* callee = mie.insn->get_method()->as_def();
        if (callee != nullptr && callee->get_code() != nullptr &&
            reached.insert(callee).second) {
          methods.push_back(callee);
        }
      }
      for (auto* e : b->succs()) {
        if (seen.insert(e->target()).second) {
          work.push_back(e->target());
        }
      }
    }
  }
  return reached;
}

std::vector<SeedDisposition> seedDispositions(const SplitResult& res) {
  std::vector<SeedDisposition> out;
  for (const auto& e : res.evaluations) {
    if (e.kind != method_splitting_impl::SplitKind::Region ||
        e.iteration != 0 || e.heads.size() != 1) {
      continue;
    }
    const bool discovery = method_splitting_impl::is_discovery_fate(e.fate);
    out.push_back(SeedDisposition{.seed = e.heads.front(),
                                  .refused = discovery ? std::optional(e.fate)
                                                       : std::nullopt,
                                  .reason = e.reason});
  }
  std::stable_sort(out.begin(), out.end(), [](const auto& a, const auto& b) {
    return a.seed < b.seed;
  });
  // A head that discovery passed on can give several regions, and so several
  // records that all say it was passed on.
  out.erase(std::unique(
                out.begin(), out.end(),
                [](const auto& a, const auto& b) { return a.seed == b.seed; }),
            out.end());
  return out;
}

std::optional<SeedDisposition> dispositionOfSeedWith(const SplitResult& res,
                                                     std::string_view marker) {
  for (const auto& rec : seedDispositions(res)) {
    auto it = res.block_markers.find(rec.seed);
    if (it == res.block_markers.end()) {
      continue;
    }
    for (const auto& name : it->second) {
      // Match a whole prefix, as `countFieldRefs` does. The name must continue
      // with the `_` between a chain's prefix and its index, so a marker never
      // selects a longer sibling prefix: `bad` must not find the head that
      // writes `badloop` fields.
      if (name.size() > marker.size() && name.starts_with(marker) &&
          name[marker.size()] == '_') {
        return rec;
      }
    }
  }
  return std::nullopt;
}

std::string seedRefusalProblem(
    const SplitResult& res,
    std::string_view marker,
    std::optional<method_splitting_impl::CandidateFate> expected) {
  auto rec = dispositionOfSeedWith(res, marker);
  std::ostringstream oss;
  if (!rec.has_value()) {
    oss << "no seed carrying '" << marker << "' was ever considered, so an "
        << "assertion that its code is absent from the splits proves nothing"
        << describeSeeds(res);
    return oss.str();
  }
  if (rec->admitted()) {
    oss << "seed '" << marker << "' was admitted, not refused"
        << describeSeeds(res);
    return oss.str();
  }
  if (expected.has_value() && rec->refused != *expected) {
    oss << "seed '" << marker << "' was refused as '"
        << method_splitting_impl::describe(*rec->refused) << "', expected '"
        << method_splitting_impl::describe(*expected) << "'"
        << describeSeeds(res);
    return oss.str();
  }
  return "";
}

std::string describeSeeds(const SplitResult& res) {
  std::ostringstream oss;
  const auto dispositions = seedDispositions(res);
  oss << "\nseed dispositions (" << dispositions.size() << "):";
  for (const auto& rec : dispositions) {
    oss << "\n  block " << rec.seed << " -> "
        << (rec.refused ? method_splitting_impl::describe(*rec.refused)
                        : "admitted");
    if (rec.reason) {
      oss << " (" << method_splitting_impl::describe(*rec.reason) << ")";
    }
    auto it = res.block_markers.find(rec.seed);
    if (it != res.block_markers.end() && !it->second.empty()) {
      oss << "  [" << it->second.front() << " ...]";
    }
  }
  return oss.str();
}

std::string describePlacement(const SplitResult& res,
                              const std::vector<std::string>& markers) {
  std::ostringstream oss;
  auto line = [&](DexMethod* m, std::string_view kind) {
    oss << "\n  " << kind << " " << m->get_name()->str() << ":";
    for (const auto& marker : markers) {
      oss << " " << marker << "=" << countFieldRefs(m, marker);
    }
  };
  oss << "\nplacement (reachable instruction counts by marker):";
  line(res.main_method, "host  ");
  for (auto* m : res.region_splits) {
    line(m, "region");
  }
  for (auto* m : res.suffix_splits) {
    line(m, "suffix");
  }
  return oss.str();
}

std::string describeSelection(const SplitResult& res) {
  std::ostringstream oss;
  auto fates = [&](std::string_view kind,
                   const method_splitting_impl::FateSnapshot& f) {
    oss << "\n" << kind << " candidates=" << f.candidates << ":";
    for (size_t i = 0; i < method_splitting_impl::kCandidateFateCount; ++i) {
      if (f.n[i] != 0) {
        oss << " " << method_splitting_impl::kCandidateFateNames[i].name << "="
            << f.n[i];
      }
    }
  };
  fates("region", res.stats.region_fates);
  fates("suffix", res.stats.suffix_fates);
  oss << "\nall_splits=" << res.stats.split_count
      << " dex_limits_hit=" << res.stats.dex_limits_hit;
  return oss.str();
}

std::vector<method_splitting_impl::CandidateEvaluation> evaluationsOf(
    const SplitResult& res,
    method_splitting_impl::SplitKind kind,
    std::optional<method_splitting_impl::CandidateFate> fate) {
  std::vector<method_splitting_impl::CandidateEvaluation> out;
  for (const auto& e : res.evaluations) {
    if (e.kind == kind && (!fate || e.fate == *fate)) {
      out.push_back(e);
    }
  }
  return out;
}

std::optional<method_splitting_impl::ClosureNetTerms> firstNetSaving(
    const SplitResult& res, method_splitting_impl::SplitKind kind) {
  for (const auto& e : res.evaluations) {
    if (e.kind == kind && e.terms) {
      return e.terms;
    }
  }
  return std::nullopt;
}

int64_t dexAddedCost(const std::string& code,
                     const method_splitting_impl::Config& cfg) {
  const auto terms = firstNetSaving(runSplitter("(I)V", code, cfg));
  always_assert_log(terms.has_value(), "the region was never evaluated");
  return terms->dex_added;
}

namespace {

// The dex code units of `m` once DedupBlocks and ReduceGotos have run, laid
// out as the dex holds it.
int64_t dexCodeUnitsAfterCleanup(DexMethod* m) {
  m->get_code()->cfg().remove_unreachable_blocks();
  m->get_code()->cfg().recompute_registers_size();
  dedup_blocks_impl::Config config;
  dedup_blocks_impl::DedupBlocks(&config, m).run();
  auto* code = m->get_code();
  ReduceGotosPass::process_code(code);
  code->cfg().remove_unreachable_blocks();
  code->clear_cfg();
  auto units = static_cast<int64_t>(code->estimate_code_units());
  for (const auto& mie : InstructionIterable(*code)) {
    units -= static_cast<int64_t>(
        mie.insn->size() - method_splitting_impl::dex_code_units(mie.insn));
  }
  code->build_cfg();
  return units;
}

} // namespace

int64_t emittedDexDelta(const SplitResult& res,
                        std::string_view sig,
                        std::string_view code_sexpr) {
  auto [cls, original] = make_test_class(sig, code_sexpr, "LMeasuredBase");
  method_splitting_impl::normalize_cfg_for_splitting(original);
  int64_t delta = dexCodeUnitsAfterCleanup(res.main_method) -
                  dexCodeUnitsAfterCleanup(original);
  for (auto* m : res.region_splits) {
    delta += dexCodeUnitsAfterCleanup(m);
  }
  for (auto* m : res.suffix_splits) {
    delta += dexCodeUnitsAfterCleanup(m);
  }
  return delta;
}

size_t typingRefusals(const SplitResult& res) {
  using F = method_splitting_impl::CandidateFate;
  size_t n = 0;
  for (auto fate :
       {F::Evaluation_LiveOutUntypable, F::Evaluation_LiveOutDemandUnmet,
        F::Evaluation_NoReturnTier, F::Evaluation_RegisterClass}) {
    n += res.stats.region_fates[fate];
  }
  return n;
}

std::vector<method_splitting_impl::CandidateEvaluation> fanEvaluations(
    const SplitResult& res) {
  std::vector<method_splitting_impl::CandidateEvaluation> out;
  for (const auto& e : res.evaluations) {
    if (e.kind == method_splitting_impl::SplitKind::Region &&
        e.heads.size() > 1) {
      out.push_back(e);
    }
  }
  return out;
}

size_t admittedSeeds(const SplitResult& res) {
  const auto dispositions = seedDispositions(res);
  return std::count_if(dispositions.begin(), dispositions.end(),
                       [](const auto& rec) { return rec.admitted(); });
}

void expectEveryCandidateHasOneFate(
    const method_splitting_impl::StatsSnapshot& stats,
    const std::vector<method_splitting_impl::CandidateEvaluation>& records,
    bool one_host) {
  using method_splitting_impl::SplitKind;
  auto check = [&](SplitKind kind,
                   const method_splitting_impl::FateSnapshot& fates,
                   const char* name) {
    always_assert_log(fates.recorded() == fates.candidates,
                      "%zu %s candidates, %zu fates", fates.candidates, name,
                      fates.recorded());
    std::array<size_t, method_splitting_impl::kCandidateFateCount> per_fate{};
    for (const auto& e : records) {
      if (e.kind == kind) {
        per_fate[static_cast<size_t>(e.fate)]++;
      }
    }
    for (size_t i = 0; i < per_fate.size(); ++i) {
      always_assert_log(
          per_fate[i] == fates.n[i], "%zu %s records at %s, %zu counted",
          per_fate[i], name,
          std::string(method_splitting_impl::kCandidateFateNames[i].name)
              .c_str(),
          fates.n[i]);
    }
  };
  check(SplitKind::Region, stats.region_fates, "region");
  check(SplitKind::Suffix, stats.suffix_fates, "suffix");
  if (!one_host) {
    return;
  }
  // Only the first iteration is checked. It scans the host alone; later
  // iterations also scan the splits, whose block ids repeat the host's.
  std::set<std::tuple<SplitKind, std::vector<cfg::BlockId>, size_t>> seen;
  for (const auto& e : records) {
    if (e.iteration == 0) {
      always_assert_log(seen.emplace(e.kind, e.heads, e.region_blocks).second,
                        "a candidate headed at B%zu has two records",
                        (size_t)e.heads.front());
    }
  }
}

std::string typeCheckFailure(DexMethod* m) {
  m->get_code()->cfg().simplify();
  IRTypeChecker checker(m);
  checker.relaxed_init_check();
  checker.run();
  return checker.good() ? std::string() : checker.what();
}

std::string allocatedTypeCheckFailure(DexMethod* m) {
  m->get_code()->cfg().simplify();
  regalloc::graph_coloring::Allocator::Config config;
  regalloc::graph_coloring::allocate(config, m);
  return typeCheckFailure(m);
}

std::vector<std::string> reachableFieldNames(DexMethod* m) {
  std::vector<std::string> names;
  auto* code = m->get_code();
  if (code == nullptr) {
    return names;
  }
  always_assert(code->cfg_built());
  auto& cfg = code->cfg();
  UnorderedSet<cfg::Block*> seen;
  std::vector<cfg::Block*> work{cfg.entry_block()};
  seen.insert(cfg.entry_block());
  while (!work.empty()) {
    auto* b = work.back();
    work.pop_back();
    for (auto& mie : ir_list::InstructionIterable(b)) {
      if (mie.insn->has_field()) {
        names.push_back(mie.insn->get_field()->get_name()->str_copy());
      }
    }
    for (auto* e : b->succs()) {
      if (seen.insert(e->target()).second) {
        work.push_back(e->target());
      }
    }
  }
  return names;
}

size_t countFieldRefsIn(const SplitResult& res,
                        std::string_view marker,
                        Where where) {
  size_t n = 0;
  if (where != Where::SuffixSplits) {
    for (auto* m : res.region_splits) {
      n += countFieldRefs(m, marker);
    }
  }
  if (where != Where::RegionSplits) {
    for (auto* m : res.suffix_splits) {
      n += countFieldRefs(m, marker);
    }
  }
  return n;
}

size_t countReturns(DexMethod* m) {
  size_t n = 0;
  for (const auto& mie : cfg::InstructionIterable(m->get_code()->cfg())) {
    n += opcode::is_a_return(mie.insn->opcode()) ? 1 : 0;
  }
  return n;
}

size_t countReturnsAfterCleanup(DexMethod* m) {
  dedup_blocks_impl::Config config;
  dedup_blocks_impl::DedupBlocks(&config, m).run();
  ReduceGotosPass::process_code(m->get_code());
  m->get_code()->cfg().remove_unreachable_blocks();
  return countReturns(m);
}

// A structural fingerprint of the outcome: which markers ended up in which
// split. Comparing split NAMES alone would miss a splitter that picks the same
// number of regions in a different place from run to run, because the name is
// `base$split$<kind>$region<index>` -- a function of kind and an emission
// counter only, so a permutation of the closures produces an identical
// multiset.
std::string splitSignature(const SplitResult& res) {
  std::vector<std::string> per_split;
  auto add = [&](DexMethod* m, std::string_view kind) {
    auto names = reachableFieldNames(m);
    std::sort(names.begin(), names.end());
    std::ostringstream oss;
    oss << kind << " " << m->get_name()->str() << " {";
    for (const auto& n : names) {
      oss << n << ",";
    }
    oss << "}";
    per_split.push_back(oss.str());
  };
  for (auto* m : res.region_splits) {
    add(m, "region");
  }
  for (auto* m : res.suffix_splits) {
    add(m, "suffix");
  }
  std::sort(per_split.begin(), per_split.end());
  std::ostringstream oss;
  for (const auto& s : per_split) {
    oss << s << "\n";
  }
  return oss.str();
}

std::pair<std::string, std::string> runTwiceAndSignatures(
    const std::function<SplitResult(std::string_view class_prefix)>&
        builder_fn) {
  auto first = builder_fn("LDetA");
  // Two runs that split nothing compare equal, so the comparison says
  // something about determinism only when the runs split.
  always_assert_log(!first.region_splits.empty() ||
                        !first.suffix_splits.empty(),
                    "the determinism fixture made no split");
  return {splitSignature(first), splitSignature(builder_fn("LDetB"))};
}

std::vector<size_t> runSplitterChained(
    std::string_view sig,
    std::string_view code_sexpr,
    size_t n_instances,
    const method_splitting_impl::Config& cfg) {
  cfg.validate();
  auto [cls, m] = make_test_class(sig, code_sexpr, "LFoo");
  DexStoresVector stores;
  stores.emplace_back("test_store");
  stores.front().get_dexen().push_back({cls});
  std::vector<size_t> per_instance_region_splits;
  per_instance_region_splits.reserve(n_instances);
  // Mark the root host compiled so the net saving counts the cold code a split
  // takes out of it. The cold splits created across re-scans are never added
  // to the profile, so they stay uncompiled and do not split further.
  InsertOnlyConcurrentSet<const DexMethod*> hot_methods;
  hot_methods.insert(m);
  const ArtTypeCheckOfOutput art_check({m});
  std::vector<DexMethod*> output{m};
  for (size_t i = 0; i < n_instances; ++i) {
    // Rebuild the ref checkers for each instance, as the 3x pass pipeline does
    // once per `run_pass`. `split_methods_in_stores` adds split methods to
    // `stores`, so a checker built from the pre-split snapshot would judge a
    // later instance's candidates without the methods earlier instances added.
    auto env = method_splitting_test::split_environment(
        stores, /* normal_primary_dex */ false);
    // Distinct name_infix per instance mirrors
    // MethodSplittingPass::m_iteration, avoiding split-method name collisions
    // across the re-scans.
    method_splitting_impl::Stats stats;
    method_splitting_impl::EvaluationLog evaluations;
    stats.evaluations = &evaluations;
    method_splitting_impl::split_methods_in_stores(
        stores, env, cfg, &stats,
        /* name_infix */ "$" + std::to_string(i) + "$", &hot_methods);
    // Every split an earlier instance made is a host of this one.
    const auto snapshot = stats.snapshot();
    expectEveryCandidateHasOneFate(snapshot, evaluations.records(),
                                   /* one_host */ false);
    for (const auto& [out, kind] : stats.added_methods) {
      (void)kind;
      output.push_back(out);
    }
    per_instance_region_splits.push_back(
        snapshot.region_fates[method_splitting_impl::CandidateFate::Emitted]);
  }
  const auto rejected = art_check.violations(output);
  always_assert_log(rejected.empty(),
                    "ART rejects what the splitter emitted from %s:\n%s",
                    std::string(code_sexpr).c_str(), rejected.c_str());
  return per_instance_region_splits;
}

bool runTwiceAndCompare(
    const std::function<SplitResult(std::string_view class_prefix)>&
        builder_fn) {
  auto [a, b] = runTwiceAndSignatures(builder_fn);
  return a == b;
}

} // namespace method_splitting_test
