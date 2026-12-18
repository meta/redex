/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "MethodSplitter.h"

#include <algorithm>

#include "ConcurrentContainers.h"
#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Debug.h"
#include "DexPosition.h"
#include "DexStore.h"
#include "DexUtil.h"
#include "IRTypeChecker.h"
#include "InitClassesWithSideEffects.h"
#include "InterDexPassMetrics.h"
#include "MethodClosures.h"
#include "MethodProfiles.h"
#include "PassManager.h"
#include "RedexContext.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "SplitRefBudget.h"
#include "Trace.h"
#include "TypeUtil.h"
#include "Walkers.h"
#include "WorkQueue.h"

namespace method_splitting_impl {

reg_t emit_box(cfg::ControlFlowGraph& cfg,
               cfg::Block* block,
               reg_t value,
               const DexType* primitive) {
  auto* wrapper = type::get_boxed_reference_type(primitive);
  always_assert_log(wrapper != nullptr, "no wrapper for %s", SHOW(primitive));
  reg_t boxed = cfg.allocate_temp();
  block->push_back(
      (new IRInstruction(OPCODE_INVOKE_STATIC))
          ->set_method(type::make_value_of_method_for_type(wrapper))
          ->set_srcs_size(1)
          ->set_src(0, value));
  block->push_back(
      (new IRInstruction(OPCODE_MOVE_RESULT_OBJECT))->set_dest(boxed));
  return boxed;
}

void emit_unbox(cfg::Block* block,
                reg_t boxed,
                reg_t dst,
                const DexType* primitive) {
  auto* wrapper = type::get_boxed_reference_type(primitive);
  always_assert_log(wrapper != nullptr, "no wrapper for %s", SHOW(primitive));
  auto* unbox = type::make_unboxing_method_for_type(wrapper);
  block->push_back((new IRInstruction(OPCODE_CHECK_CAST))
                       ->set_type(wrapper)
                       ->set_src(0, boxed));
  block->push_back(
      (new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))->set_dest(boxed));
  block->push_back((new IRInstruction(OPCODE_INVOKE_VIRTUAL))
                       ->set_method(unbox)
                       ->set_srcs_size(1)
                       ->set_src(0, boxed));
  block->push_back((new IRInstruction(opcode::move_result_for_invoke(unbox)))
                       ->set_dest(dst));
}

} // namespace method_splitting_impl

namespace {

using namespace method_splitting_impl;

const DexString* get_split_method_name(
    const SplittableClosure& splittable_closure,
    const std::string& name_infix,
    size_t index) {
  auto* method = splittable_closure.method_closures->method;
  std::string_view base_name = method::is_init(method)     ? "$init$"
                               : method::is_clinit(method) ? "$clinit$"
                                                           : method->str();
  // Region splits carry a `$region` discriminator after the kind so they stay
  // distinguishable from suffix splits in size reports and stack traces even
  // when names are obfuscated.
  std::string subkind = splittable_closure.is_region() ? "$region" : "";
  return DexString::make_string(base_name + "$split$" +
                                describe(splittable_closure.hot_split_kind) +
                                subkind + name_infix + std::to_string(index));
}

// The proto of `splittable_closure`'s split: its arguments, and as return type
// the host's own for a suffix, whose split returns from the host, or its
// plan's for a region, whose split returns to the call block in the host.
DexProto* get_split_proto(const SplittableClosure& splittable_closure,
                          const std::vector<const DexType*>& arg_types) {
  auto* rtype = splittable_closure.is_region()
                    ? splittable_closure.region_plan->split_rtype()
                    : splittable_closure.method_closures->method->get_proto()
                          ->get_rtype();
  return DexProto::make_proto(
      rtype,
      // TODO: Remove overhead.
      DexTypeList::make_type_list(std::vector<const DexType*>(arg_types)));
}

ConcurrentSet<DexMethod*> split_splittable_closures(
    bool fix_new_hot_split_registration,
    const std::optional<IRTypeCheckerConfig>& type_checker_config,
    const std::vector<DexClasses*>& dexen,
    int32_t min_sdk,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    size_t reserved_trefs,
    size_t reserved_mrefs,
    const ConcurrentMap<DexType*, std::vector<SplittableClosure>>&
        splittable_closures,
    const std::string& name_infix,
    AtomicMap<std::string, size_t>* uniquifiers,
    Stats* stats,
    UnorderedMap<DexClasses*, std::unique_ptr<DexState>>* dex_states,
    InsertOnlyConcurrentMap<DexMethod*, SplitKind>* concurrent_added_methods,
    ConcurrentSet<DexMethod*>* concurrent_split_methods,
    InsertOnlyConcurrentSet<const DexMethod*>* concurrent_hot_methods,
    InsertOnlyConcurrentMap<DexMethod*, DexMethod*>*
        concurrent_new_hot_split_methods) {
  Timer t("split");
  ConcurrentSet<DexMethod*> concurrent_affected_methods;
  auto process_dex = [&](DexClasses* dex) {
    std::vector<const SplittableClosure*> ranked_splittable_closures;
    for (auto* cls : *dex) {
      auto it = splittable_closures.find(cls->get_type());
      if (it == splittable_closures.end()) {
        continue;
      }
      for (const auto& c : it->second) {
        ranked_splittable_closures.push_back(&c);
      }
    }
    if (ranked_splittable_closures.empty()) {
      return;
    }

    auto& dex_state = dex_states->at(dex);
    if (!dex_state) {
      dex_state =
          std::make_unique<DexState>(min_sdk, init_classes_with_side_effects,
                                     *dex, reserved_trefs, reserved_mrefs);
    }

    std::sort(ranked_splittable_closures.begin(),
              ranked_splittable_closures.end(), [](auto* c, auto* d) {
                return precedes<CandidateOrder::Emission>(*c, *d);
              });
    UnorderedSet<DexMethod*> affected_methods;
    auto record = [stats](const SplittableClosure& sc, CandidateFate fate,
                          const DexMethod* split = nullptr) {
      stats->record(
          sc.kind, [&sc] { return sc.head_ids(); }, sc.net_terms, fate,
          sc.covered_code_units, split, /* reason */ std::nullopt,
          sc.region_block_count());
    };
    bool refused_split = false;
    for (const auto* splittable_closure : ranked_splittable_closures) {
      auto* method = splittable_closure->method_closures->method;
      // The region's continuations, read from the current CFG: an earlier
      // split in the same method may have redirected the out-edges discovery
      // saw. A region whose continuations no longer have the shape its plan
      // was costed for, such as a multi-exit region that gained an exit, is
      // not emitted, rather than wired to a stale block.
      std::optional<RegionEmission> region;
      if (splittable_closure->is_region()) {
        auto live_exits = resolve_live_exits(*splittable_closure->region_plan,
                                             splittable_closure->closures);
        if (!live_exits) {
          record(*splittable_closure,
                 CandidateFate::Emission_StaleContinuation);
          continue;
        }
        region = RegionEmission{.plan = &*splittable_closure->region_plan,
                                .exits = std::move(*live_exits)};
      }
      auto arg_types = splittable_closure->get_arg_types();
      // A region split's return type can add a type-ref too. Collect it so
      // `account_for_added_split_method` charges it, deduped against the
      // argument types, before the split is admitted.
      std::vector<const DexType*> extra_type_refs;
      std::vector<DexMethodRef*> extra_method_refs;
      if (splittable_closure->region_plan.has_value()) {
        splittable_closure->region_plan->collect_refs(extra_type_refs,
                                                      extra_method_refs);
      }
      // Every split adds its own method ref, so once they run out every later
      // candidate is refused here too. A candidate refused for the other refs
      // it adds, type refs or the method refs its boxing calls, does not stop
      // a later one that adds fewer.
      if (!account_for_added_split_method(arg_types, extra_type_refs,
                                          extra_method_refs, dex_state.get())) {
        record(*splittable_closure, CandidateFate::Emission_DexLimit);
        refused_split = true;
        continue;
      }
      std::string id =
          method->get_class()->str() + "." + method->get_name()->str();
      size_t index = uniquifiers->fetch_add(id, 1);
      const auto* split_name =
          get_split_method_name(*splittable_closure, name_infix, index);
      // The name may belong to a method that is not a split of this one: a
      // split made by an earlier run, or a method whose name a constructor's
      // split shares, such as `$init$` for `<init>`. Reusing it would replace
      // that method's code. Unlike `DexMethod::get_unique_name`, which appends
      // its own suffix, this keeps the splits' index numbering.
      auto* split_proto = get_split_proto(*splittable_closure, arg_types);
      while (DexMethod::get_method(method->get_class(), split_name,
                                   split_proto) != nullptr) {
        split_name = get_split_method_name(*splittable_closure, name_infix,
                                           uniquifiers->fetch_add(id, 1));
      }
      auto split_method = SplitMethod::create(
          *splittable_closure, method->get_class(), split_name, arg_types,
          type_checker_config, std::move(region));
      auto* new_method = split_method.get_new_method();

      new_method->rstate.set_dont_inline(); // Don't undo our work.
      if (method->rstate.too_large_for_inlining_into()) {
        new_method->rstate.set_too_large_for_inlining_into();
      }
      if (method->rstate.no_optimizations()) {
        new_method->rstate.set_no_optimizations();
      }

      split_method.add_to_target();
      split_method.apply_code_changes();

      if (splittable_closure->is_large_packed_switch) {
        if (splittable_closure->destroys_large_packed_switch) {
          stats->destroyed_large_packed_switches++;
        } else {
          stats->kept_large_packed_switches++;
        }
        if (splittable_closure->creates_large_sparse_switch) {
          stats->created_large_sparse_switches++;
        }
      }
      stats->added_code_size += splittable_closure->added_code_size;
      stats->split_code_size += new_method->get_code()->estimate_code_units();
      if (splittable_closure->closures.size() == 1) {
        stats->split_count_simple++;
      } else {
        stats->split_count_switches++;
        stats->split_count_switch_cases += splittable_closure->closures.size();
      }
      switch (splittable_closure->hot_split_kind.value()) {
      case HotSplitKind::Hot: {
        stats->hot_split_count++;
        if (concurrent_new_hot_split_methods != nullptr) {
          const auto* ptr = concurrent_new_hot_split_methods->get(method);
          auto* hot_root_method = ptr != nullptr ? *ptr : method;
          concurrent_new_hot_split_methods->emplace(new_method,
                                                    hot_root_method);
        }
        if ((concurrent_hot_methods != nullptr) &&
            (concurrent_hot_methods->count(method) != 0u)) {
          // The split inherits the root's profile stats via
          // `concurrent_new_hot_split_methods` above, so it is compiled too and
          // must join the hot set for later iterations to see it as one.
          // Re-inserting `method` (the historical behaviour, kept when the flag
          // is off) is a no-op: the guard has already proven it present.
          concurrent_hot_methods->insert(
              fix_new_hot_split_registration ? new_method : method);
        }
        break;
      }
      case HotSplitKind::HotCold:
        stats->hot_cold_split_count++;
        break;
      case HotSplitKind::Cold:
        stats->cold_split_count++;
        break;
      default:
        not_reached();
      }
      concurrent_split_methods->insert(method);
      affected_methods.insert(method);
      affected_methods.insert(new_method);
      const auto kind = splittable_closure->kind;
      concurrent_added_methods->emplace(new_method, kind);
      record(*splittable_closure, CandidateFate::Emitted, new_method);
      if (kind == SplitKind::Suffix) {
        if (splittable_closure->below_legacy_floors) {
          stats->suffix_sub_floor_emitted++;
        }
        continue;
      }
      // Add the region's predicted terms to the stats only once it is emitted.
      // Summing them across iterations is valid: ordinary split methods are not
      // baseline-profile compiled, so later splitting does not count the same
      // saved code twice.
      const auto& terms = splittable_closure->net_terms.value();
      stats->region_emitted_predicted_saved += terms.saved;
      stats->region_emitted_predicted_added_ccuc += terms.added_ccuc;
      stats->region_emitted_predicted_dex_added += terms.dex_added;
      stats->region_emitted_dup_code_units +=
          splittable_closure->duplicated_dex_code_units;
      if (std::holds_alternative<ReturnSelector>(
              splittable_closure->region_plan->ret())) {
        stats->region_multi_exit_emitted++;
      }
    }
    for (auto* m : UnorderedIterable(affected_methods)) {
      // Every affected method is a host the splitter changed or a split it
      // built on a copy of its host's CFG, so its CFG is built.
      always_assert_log(m->get_code() != nullptr && m->get_code()->cfg_built(),
                        "%s", SHOW(m));
      m->get_code()->cfg().remove_unreachable_blocks();
    }
    if (refused_split && dex_state->record_refusal()) {
      stats->dex_limits_hit++;
    }
    // Another iteration over a dex that can take no more method refs could
    // only refuse its candidates.
    if (dex_state->can_insert_method_ref()) {
      insert_unordered_iterable(concurrent_affected_methods, affected_methods);
    }
  };
  workqueue_run<DexClasses*>(process_dex, dexen);
  return concurrent_affected_methods;
}

// What splitting closures needs across the iterations of one run: the scope,
// per-dex reference accounting, and the uniquifiers that keep split names
// distinct.
class SplitRun {
 public:
  SplitRun(DexStoresVector& stores,
           int32_t min_sdk,
           bool create_init_class_insns,
           size_t reserved_mrefs,
           size_t reserved_trefs,
           const std::optional<IRTypeCheckerConfig>& type_checker_config)
      : m_scope(build_class_scope(stores)),
        m_init_classes_with_side_effects(m_scope, create_init_class_insns),
        m_min_sdk(min_sdk),
        m_type_checker_config(type_checker_config),
        m_reserved_mrefs(reserved_mrefs),
        m_reserved_trefs(reserved_trefs) {
    for (auto& store : stores) {
      for (auto& dex : store.get_dexen()) {
        m_dexen.push_back(&dex);
        m_dex_states[&dex];
      }
    }
  }

  const Scope& scope() const { return m_scope; }

  struct Result {
    // The changed methods of the dexes that still have room for another
    // method reference, for another iteration.
    ConcurrentSet<DexMethod*> revisit;
    // The methods that got at least one split.
    ConcurrentSet<DexMethod*> split;
  };

  // Splits `splittable_closures`, keyed by the type of their method's class,
  // and appends every new split to `stats`.
  Result split(
      bool fix_new_hot_split_registration,
      const ConcurrentMap<DexType*, std::vector<SplittableClosure>>&
          splittable_closures,
      const std::string& name_infix,
      Stats* stats,
      InsertOnlyConcurrentSet<const DexMethod*>* concurrent_hot_methods,
      InsertOnlyConcurrentMap<DexMethod*, DexMethod*>*
          concurrent_new_hot_split_methods) {
    Result result;
    InsertOnlyConcurrentMap<DexMethod*, SplitKind> concurrent_added_methods;
    result.revisit = split_splittable_closures(
        fix_new_hot_split_registration, m_type_checker_config, m_dexen,
        m_min_sdk, m_init_classes_with_side_effects, m_reserved_trefs,
        m_reserved_mrefs, splittable_closures, name_infix, &m_uniquifiers,
        stats, &m_dex_states, &concurrent_added_methods, &result.split,
        concurrent_hot_methods, concurrent_new_hot_split_methods);
    // Transfer per-iteration newly-emitted splits into Stats. Sort by
    // method identity so the append order is deterministic across
    // runs (ConcurrentMap iteration is not).
    auto sorted = unordered_to_ordered(
        concurrent_added_methods, [](const auto& a, const auto& b) {
          return compare_dexmethods(a.first, b.first);
        });
    stats->added_methods.reserve(stats->added_methods.size() + sorted.size());
    for (const auto& [m, kind] : sorted) {
      stats->added_methods.emplace_back(m, kind);
    }
    return result;
  }

 private:
  Scope m_scope;
  init_classes::InitClassesWithSideEffects m_init_classes_with_side_effects;
  int32_t m_min_sdk;
  const std::optional<IRTypeCheckerConfig>& m_type_checker_config;
  size_t m_reserved_mrefs;
  size_t m_reserved_trefs;
  std::vector<DexClasses*> m_dexen;
  UnorderedMap<DexClasses*, std::unique_ptr<DexState>> m_dex_states;
  AtomicMap<std::string, size_t> m_uniquifiers;
};

// Whether `b` may have run in interaction `i`: one of its SourceBlocks has a
// nonzero value there.
bool may_have_run(const cfg::Block* b, size_t i) {
  bool ran{false};
  source_blocks::foreach_source_block(b, [&](const auto* sb) {
    const auto val = i < sb->vals_size ? sb->get_val(i) : std::nullopt;
    ran |= val && *val != 0.0f;
  });
  return ran;
}

// The split's copy of a block that the host still runs starts with the host's
// counts, which describe the host's runs. Set the copy's known counts to zero
// unless the split may have run it on its own path. Only the copies change:
// host counts, unknown counts and counts of blocks only the split runs stay.
// `deep_copy` keeps block ids, so a block and its copy have the same id. This
// runs after the host is rewired and before either CFG is pruned.
// Counts are set to zero rather than scaled by zero, because infinity times
// zero is unknown.
void normalize_shared_source_blocks(const SplittableClosure& sc,
                                    cfg::ControlFlowGraph& host_cfg,
                                    cfg::ControlFlowGraph& split_cfg) {
  if (g_redex->disable_violation_fixes) {
    return;
  }
  const auto host_reached = host_cfg.visit();
  const auto split_reached = split_cfg.visit();
  auto is_shared = [&](const cfg::Block* b) {
    return host_reached[b->id()] && split_reached[b->id()];
  };
  // A head, or a block that only the split still reaches, counts the split's
  // own runs. Any other block the host still reaches also counts the host's.
  auto is_own = [&](const cfg::Block* b) {
    return split_reached[b->id()] &&
           (!host_reached[b->id()] || sc.grouped_heads.contains(b->id()));
  };
  UnorderedSet<const ReducedBlock*> components;
  for (const auto* closure : sc.closures) {
    insert_unordered_iterable(components, closure->reduced_components);
  }
  size_t interactions{0};
  for (const auto* rb : UnorderedIterable(components)) {
    for (const auto* block : UnorderedIterable(rb->blocks)) {
      if (is_shared(block)) {
        source_blocks::foreach_source_block(block, [&](const auto* sb) {
          interactions = std::max(interactions, size_t{sb->vals_size});
        });
      }
    }
  }
  // `blocks()` lists each reduced block after all of its predecessors, with
  // loops collapsed into one block, so one pass in that order decides every
  // predecessor before the block itself.
  const auto reduced_blocks = sc.method_closures->rcfg->blocks();
  for (size_t i = 0; i < interactions; ++i) {
    UnorderedSet<const ReducedBlock*> protected_blocks;
    for (const auto* rb : reduced_blocks) {
      if (!components.contains(rb)) {
        continue;
      }
      // A block's copies keep their counts when the block, or any block before
      // it, may have run on the split's own path, even behind a zero head.
      const bool is_protected =
          unordered_any_of(rb->preds,
                           [&](const auto* e) {
                             redex_assert(e->src->id < rb->id);
                             return protected_blocks.contains(e->src);
                           }) ||
          unordered_any_of(rb->blocks, [&](const auto* b) {
            return is_own(b) && may_have_run(b, i);
          });
      if (is_protected) {
        protected_blocks.insert(rb);
        continue;
      }
      for (const auto* block : UnorderedIterable(rb->blocks)) {
        if (!is_shared(block)) {
          continue;
        }
        auto* copy = split_cfg.get_block(block->id());
        source_blocks::foreach_source_block(copy, [&](auto* sb) {
          if (i < sb->vals_size) {
            sb->apply_at(i, [](auto& val) {
              if (val) {
                val->val = 0.0f;
              }
            });
          }
        });
      }
    }
  }
}

} // namespace

namespace method_splitting_impl {

namespace {

// Entry block for a split method: load-param for each arg with a type, then
// const-def synthesis for the args without one.
cfg::Block* create_split_entry_block(
    cfg::ControlFlowGraph& split_cfg,
    const SplittableClosure& splittable_closure) {
  auto* split_entry_block = split_cfg.create_block();
  for (const auto& arg : splittable_closure.args) {
    if (arg.type != nullptr) {
      split_entry_block->push_back(
          (new IRInstruction(opcode::load_opcode(arg.type)))
              ->set_dest(arg.reg));
    }
  }
  for (const auto& arg : splittable_closure.args) {
    if (arg.type == nullptr) {
      if (arg.def->has_move_result_pseudo()) {
        split_entry_block->push_back(new IRInstruction(*arg.def));
        split_entry_block->push_back(
            (new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))
                ->set_dest(arg.reg));
      } else {
        split_entry_block->push_back(
            (new IRInstruction(*arg.def))->set_dest(arg.reg));
      }
    }
  }
  split_cfg.set_entry_block(split_entry_block);
  return split_entry_block;
}

// The host method's CFG copied whole: positions, source blocks and try markers
// come across with their parent chains, and block ids are kept. The caller
// trims the copy down to the split's body.
std::unique_ptr<IRCode> clone_host_cfg(DexMethod* method) {
  auto split_code =
      std::make_unique<IRCode>(std::make_unique<cfg::ControlFlowGraph>());
  split_code->set_debug_item(std::make_unique<DexDebugItem>());
  // NOTE for callers building non-suffix splits (e.g. cold mid-method
  // regions): `deep_copy` preserves ALL edges of the original cfg --
  // including those crossing what the caller may consider a region
  // boundary. The split body will continue to execute past that
  // boundary unless the caller explicitly truncates it. For suffix
  // splits the boundary IS the original method's return so no
  // truncation is needed. For region splits, the caller must walk
  // the region's exit edges in `split_cfg` and send each one to a
  // block holding a `return-*` instruction -- otherwise the split
  // body runs the continuation's code, and then the call block's `goto`
  // to the continuation runs it a second time. See `create_region_split`
  // below for the canonical truncation pattern.
  method->get_code()->cfg().deep_copy(&split_code->cfg());
  return split_code;
}

// The private static split method with body `split_code`, made concrete.
DexMethod* make_split_method(DexType* target_type,
                             const DexString* split_name,
                             DexProto* split_proto,
                             std::unique_ptr<IRCode> split_code) {
  auto* split_method_ref =
      DexMethod::make_method(target_type, split_name, split_proto);
  DexAccessFlags split_access_flags =
      DexAccessFlags::ACC_PRIVATE | DexAccessFlags::ACC_STATIC;
  auto* split_method = split_method_ref->make_concrete(
      split_access_flags, std::move(split_code), /* is_virtual */ false);
  split_method->set_deobfuscated_name(show_deobfuscated(split_method));
  return split_method;
}

// A synthetic SourceBlock for `method`, modeled on `donor`'s, or null when the
// donor has none. A split of any kind other than Hot is cold, so its synthetic
// block gets the value 0. A Hot split keeps the donor's values, and so does a
// top-level switch case that a switch-outlining pass splits, which has no kind.
std::unique_ptr<SourceBlock> make_synthetic_sb(
    cfg::Block* donor,
    DexMethod* method,
    const std::optional<HotSplitKind>& kind) {
  auto* template_sb = source_blocks::get_first_source_block(donor);
  if (template_sb == nullptr) {
    return nullptr;
  }
  std::optional<SourceBlock::Val> opt_val;
  // TODO: For the hot case, compute "maximum" val over all closures.
  if (kind.has_value() && *kind != HotSplitKind::Hot) {
    opt_val = SourceBlock::Val{0, 0};
  }
  return source_blocks::clone_as_synthetic(template_sb, method, opt_val);
}

// A new host block that invokes `split` with the typed arguments, carrying
// `sb` and a generated position. The caller appends what follows the invoke.
cfg::Block* make_launchpad(cfg::ControlFlowGraph& cfg,
                           DexMethod* host,
                           DexMethod* split,
                           const std::vector<ClosureArgument>& args,
                           std::unique_ptr<SourceBlock> sb) {
  auto* launchpad = cfg.create_block();
  auto* invoke = (new IRInstruction(OPCODE_INVOKE_STATIC))
                     ->set_method(split)
                     ->set_srcs_size(split->get_proto()->get_args()->size());
  src_index_t i = 0;
  for (const auto& arg : args) {
    if (arg.type != nullptr) {
      invoke->set_src(i++, arg.reg);
    }
  }
  // srcs_size is the proto arg count, and get_arg_types() builds the proto
  // from the SAME `type != nullptr` filter this loop uses -- so the two counts
  // agree and every source register is initialized.
  always_assert(i == invoke->srcs_size());
  launchpad->push_back(invoke);
  // Add source-block and position to otherwise naked launchpad
  auto it = launchpad->get_first_insn();
  if (sb) {
    launchpad->insert_before(it, std::move(sb));
  }
  auto pos = std::make_unique<DexPosition>(
      DexString::make_string("RedexGenerated"), 0);
  pos->bind(DexString::make_string(show_deobfuscated(host)));
  cfg.insert_before(launchpad, it, std::move(pos));
  return launchpad;
}

// Turns the split's copy of the host switch `sw` into its dispatcher: strips
// everything before the switch instruction except positions (a later position
// may name one as its parent), and deletes every throw edge and every case
// edge to a block outside `keep`. Returns the default edge when its target is
// outside `keep` too, for the caller to dispose of.
//
// Unlike `ControlFlowGraph::remove_insn`, `Block::remove_mie` does not delete
// the throw edges that the stripped instructions justified. A `switch` cannot
// throw, so without this a dispatcher that sat in a `try` would keep throw
// successors although it has no throwing instruction.
cfg::Edge* strip_dispatcher(cfg::ControlFlowGraph& split_cfg,
                            cfg::Block* sw,
                            const UnorderedSet<cfg::BlockId>& keep) {
  auto switch_it = sw->get_last_insn();
  always_assert(switch_it != sw->end());
  always_assert(opcode::is_switch(switch_it->insn->opcode()));
  for (auto it = sw->begin(); it != switch_it;) {
    // Positions might be needed for parent references, we need to keep them
    if (it->type != MFLOW_POSITION) {
      it = sw->remove_mie(it);
    } else {
      it++;
    }
  }
  split_cfg.delete_succ_edge_if(sw, [&](const cfg::Edge* e) {
    return e->type() == cfg::EDGE_THROW ||
           (e->type() == cfg::EDGE_BRANCH && !keep.contains(e->target()->id()));
  });
  auto* default_edge = split_cfg.get_succ_edge_of_type(sw, cfg::EDGE_GOTO);
  return default_edge != nullptr && !keep.contains(default_edge->target()->id())
             ? default_edge
             : nullptr;
}

// The split's copy of a host switch, turned into the dispatcher over the case
// heads the split takes.
struct SplitDispatcher {
  cfg::Block* block;
  // The default edge when its target is not a taken head, for the caller to
  // dispose of; null otherwise.
  cfg::Edge* ungrouped_default;

  // Re-seeds the dispatcher's SourceBlock, which the strip removed, from the
  // host switch's, once the split method exists.
  void seed_source_block(const SplittableClosure& sc, DexMethod* split) const {
    if (auto sb =
            make_synthetic_sb(sc.switch_block, split, sc.hot_split_kind)) {
      block->insert_before(block->get_first_insn(), std::move(sb));
    }
  }
};

// Builds the dispatcher for `sc`, a split that takes several cases of the
// switch `sc.switch_block`. `split_cfg` is a clone of the host's cfg.
SplitDispatcher make_split_dispatcher(cfg::ControlFlowGraph& split_cfg,
                                      const SplittableClosure& sc) {
  auto* block = split_cfg.get_block(sc.switch_block->id());
  auto* ungrouped_default =
      strip_dispatcher(split_cfg, block, sc.grouped_heads);
  return SplitDispatcher{.block = block,
                         .ungrouped_default = ungrouped_default};
}

// Applies `edit` to the host switch `sw`; the split takes the switch's edges
// into `taken_heads`. Each edge gets the edit that `host_switch_edge_edit`
// gives it. An edge redirected to a call block goes to the block
// `launchpad_for` returns, and `launchpad_for` is called once per such edge,
// in case-key order with the default first.
void edit_host_switch(
    cfg::ControlFlowGraph& cfg,
    cfg::Block* sw,
    HostSwitchEdit edit,
    const UnorderedSet<cfg::BlockId>& taken_heads,
    const std::function<cfg::Block*(const cfg::Edge*)>& launchpad_for) {
  const auto edge_edit = [&](const cfg::Edge* e) {
    return host_switch_edge_edit(edit, taken_heads.contains(e->target()->id()),
                                 e->type() == cfg::EDGE_GOTO);
  };
  switch (edit) {
  case HostSwitchEdit::None:
    not_reached();
  case HostSwitchEdit::Retarget: {
    // The edges that move, in case-key order with the default first, so the
    // call blocks `launchpad_for` makes do not depend on the order earlier
    // edits left `sw`'s successor list in. Retargeting an edge moves it within
    // that list, so the walk is over this copy.
    std::vector<cfg::Edge*> moving;
    for (auto* e : sw->succs()) {
      always_assert(edge_edit(e) != SwitchEdgeEdit::Delete);
      if (edge_edit(e) == SwitchEdgeEdit::ToLaunchpad) {
        moving.push_back(e);
      }
    }
    std::sort(moving.begin(), moving.end(),
              [](const cfg::Edge* a, const cfg::Edge* b) {
                return a->case_key() < b->case_key();
              });
    for (auto* e : moving) {
      cfg.set_edge_target(e, launchpad_for(e));
    }
    return;
  }
  case HostSwitchEdit::DeleteGrouped: {
    cfg.delete_succ_edge_if(sw, [&](const cfg::Edge* e) {
      return e->type() != cfg::EDGE_THROW &&
             edge_edit(e) == SwitchEdgeEdit::Delete;
    });
    auto* default_edge = cfg.get_succ_edge_of_type(sw, cfg::EDGE_GOTO);
    if (default_edge != nullptr &&
        edge_edit(default_edge) == SwitchEdgeEdit::ToLaunchpad) {
      cfg.set_edge_target(default_edge, launchpad_for(default_edge));
    }
    return;
  }
  }
}

// The position in effect where `from` leaves the region, to clone into a block
// synthesized in its place. Null if no position with a file is in effect there.
//
// Nothing supplies a position for a block created after the CFG was built.
// `ControlFlowGraph::linearize` never derives one. The propagation in
// `find_block_boundaries` runs only on the NEXT build, and it reads the LINEAR
// predecessor. So it would keep the position of whatever block the layout
// happened to place first, not that of the CFG exit.
//
// This is line attribution, not correctness: `needs_pos` (DedupBlocks,
// MethodClosures) and `needs_position` (DexAssessments) both ask whether an
// instruction can throw, and a `return` cannot. On a goto or fallthrough exit
// the clone is redundant and cleans itself up: layout puts the synthesized
// block right after `from`, the clone equals the position already in force, and
// `remove_redundant_positions` drops it at linearize time. The clone matters on
// a branch-target exit, where the synthesized block lands elsewhere entirely:
// an `if` whose arms both exit, a `switch` case that exits, or every case of a
// switch whose cases one split takes.
DexPosition* exit_position(cfg::ControlFlowGraph& cfg, cfg::Block* from) {
  // The last position entry in `from` is the one in effect where it ends. It
  // can follow the last instruction, as the position
  // `InstructionSequenceOutliner` restores after an outlined invoke does.
  DexPosition* pos = nullptr;
  for (const auto& mie : *from) {
    if (mie.type == MFLOW_POSITION) {
      pos = mie.pos.get();
    }
  }
  // A block with no position of its own continues the one its predecessors
  // leave in effect, which `get_dbg_pos` finds.
  if (pos == nullptr) {
    auto first = from->get_first_insn();
    if (first != from->end()) {
      pos = cfg.get_dbg_pos(from->to_cfg_instruction_iterator(first));
    }
  }
  // The debug-info writer drops a position with no file, so clone the nearest
  // position up the parent chain that has one.
  return pos == nullptr ? nullptr : skip_fileless(pos);
}

// The `aput`, the `aget` and the `move-result-pseudo` after that `aget` for an
// array of `element`.
struct ArrayAccess {
  IROpcode put;
  IROpcode get;
  IROpcode get_result;
};

ArrayAccess array_access(const DexType* element) {
  if (type::is_object(element)) {
    return {OPCODE_APUT_OBJECT, OPCODE_AGET_OBJECT,
            IOPCODE_MOVE_RESULT_PSEUDO_OBJECT};
  }
  if (type::is_wide_type(element)) {
    return {OPCODE_APUT_WIDE, OPCODE_AGET_WIDE,
            IOPCODE_MOVE_RESULT_PSEUDO_WIDE};
  }
  return {OPCODE_APUT, OPCODE_AGET, IOPCODE_MOVE_RESULT_PSEUDO};
}

// What a region split's return block returns: the plan's shape, the index of
// one exit of a multi-exit region, or a typed dummy for the default edge of a
// switch group's copied switch, which never executes.
enum class ReturnKind : uint8_t { Live, Selector, Dummy };

// A return block's kind, and for `Selector` the index of its exit.
struct ReturnSite {
  ReturnKind kind;
  int32_t selector{0};
};

// A fresh return block in the split for `site`: for a live or selector return,
// it stands in for the region exits that leave one block for one continuation.
// `pos_from` supplies the
// return's line attribution (see `exit_position`) and `sb_donor` its
// SourceBlock, which is recorded in `pending_source_blocks` and applied once
// the split method exists. For exits of the region, live or selector, both
// are the block they leave, which keeps position and hotness together, the way
// `split_blocks` in `MethodClosures` does.
cfg::Block* emit_return_block(
    cfg::ControlFlowGraph& split_cfg,
    const RegionPlan& plan,
    ReturnSite site,
    cfg::Block* pos_from,
    cfg::Block* sb_donor,
    std::vector<std::pair<cfg::Block*, cfg::Block*>>& pending_source_blocks) {
  auto* rb = split_cfg.create_block();
  if (auto* pos = exit_position(split_cfg, pos_from)) {
    split_cfg.insert_before(rb, rb->begin(),
                            std::make_unique<DexPosition>(*pos));
  }
  pending_source_blocks.emplace_back(rb, sb_donor);
  const auto& ret = plan.ret();
  if (site.kind == ReturnKind::Selector) {
    always_assert(std::holds_alternative<ReturnSelector>(ret));
    reg_t tmp = split_cfg.allocate_temp();
    rb->push_back((new IRInstruction(OPCODE_CONST))
                      ->set_dest(tmp)
                      ->set_literal(site.selector));
    rb->push_back((new IRInstruction(OPCODE_RETURN))->set_src(0, tmp));
    return rb;
  }
  if (site.kind == ReturnKind::Dummy &&
      std::holds_alternative<ReturnDirect>(ret)) {
    // The default edge of the split's copy of the switch, which never
    // executes: the host sends only grouped case keys into the call block, but
    // the copied switch must stay well-formed. The result register is defined
    // only inside the real case bodies, so returning it here would be a use
    // without a def. Instead the block returns a fresh `0` or null of the
    // right type. A wide dummy needs the register pair and `const-wide`: a
    // narrow `const 0` writes only the low half, so `return-wide` would see
    // (ZERO, TOP) and fail the type checker.
    const auto& direct = std::get<ReturnDirect>(ret).value;
    const bool wide = type::is_wide_type(direct.type);
    reg_t tmp =
        wide ? split_cfg.allocate_wide_temp() : split_cfg.allocate_temp();
    rb->push_back((new IRInstruction(wide ? OPCODE_CONST_WIDE : OPCODE_CONST))
                      ->set_dest(tmp)
                      ->set_literal(0));
    rb->push_back((new IRInstruction(opcode::return_opcode(direct.type)))
                      ->set_src(0, tmp));
    return rb;
  }
  if (std::holds_alternative<ReturnVoid>(ret)) {
    rb->push_back(new IRInstruction(OPCODE_RETURN_VOID));
  } else if (const auto* direct = std::get_if<ReturnDirect>(&ret)) {
    rb->push_back((new IRInstruction(opcode::return_opcode(direct->value.type)))
                      ->set_src(0, direct->value.reg));
  } else {
    // Allocate the array, store each result at its index, and return it.
    // `new-array` and one `aput` per element build every array type, and
    // `region_shape_cost` charges exactly that. `filled-new-array` would be
    // shorter for an `int[]` or `Object[]` of up to five values, but it builds
    // no `float[]`, and more values need consecutive registers (`/range`), so
    // one shape serves every array. A reference goes into an `Object[]` as is;
    // an element the call block unboxes is boxed into its wrapper first.
    const auto& array = std::get<ReturnArray>(ret);
    const auto access = array_access(array.element);
    auto* array_type = type::make_array_type(array.element);
    reg_t sz = split_cfg.allocate_temp();
    reg_t arr = split_cfg.allocate_temp();
    rb->push_back(
        (new IRInstruction(OPCODE_CONST))
            ->set_dest(sz)
            ->set_literal(static_cast<int32_t>(array.elements.size())));
    rb->push_back((new IRInstruction(OPCODE_NEW_ARRAY))
                      ->set_type(array_type)
                      ->set_src(0, sz));
    rb->push_back(
        (new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))->set_dest(arr));
    // One index register serves every element: each `const` sets it right
    // before the `aput` that reads it. A register per element would only make
    // the split need more registers.
    reg_t idx = split_cfg.allocate_temp();
    for (size_t i = 0; i < array.elements.size(); i++) {
      const auto& e = array.elements[i];
      const reg_t val = e.unpack == Unpack::Box
                            ? emit_box(split_cfg, rb, e.value.reg, e.value.type)
                            : e.value.reg;
      rb->push_back((new IRInstruction(OPCODE_CONST))
                        ->set_dest(idx)
                        ->set_literal(static_cast<int32_t>(i)));
      rb->push_back((new IRInstruction(access.put))
                        ->set_src(0, val)
                        ->set_src(1, arr)
                        ->set_src(2, idx));
    }
    rb->push_back((new IRInstruction(OPCODE_RETURN_OBJECT))->set_src(0, arr));
  }
  return rb;
}

// Stores the split's results into the host's registers after the call block's
// invoke: nothing for void, the single value into its register, or each array
// element into its result register, cast back to its precise type where the
// plan says so. For a multi-exit region, moves the exit index into a fresh
// register and returns that register; returns nullopt for every other plan.
std::optional<reg_t> emit_unpack(cfg::ControlFlowGraph& cfg,
                                 cfg::Block* launchpad,
                                 const RegionPlan& plan,
                                 DexMethod* split) {
  const auto& ret = plan.ret();
  if (std::holds_alternative<ReturnVoid>(ret)) {
    return std::nullopt;
  }
  if (std::holds_alternative<ReturnSelector>(ret)) {
    reg_t sel = cfg.allocate_temp();
    launchpad->push_back(
        (new IRInstruction(opcode::move_result_for_invoke(split)))
            ->set_dest(sel));
    return sel;
  }
  if (const auto* ret_direct = std::get_if<ReturnDirect>(&ret)) {
    const auto* direct = &ret_direct->value;
    // A wide result lands in the register PAIR `reg`/`reg + 1`, so the
    // register file has to include the high half. The `move-result` opcode
    // comes from the split's proto.
    reg_t needed = direct->reg + (type::is_wide_type(direct->type) ? 2 : 1);
    cfg.set_registers_size(std::max(cfg.get_registers_size(), needed));
    launchpad->push_back(
        (new IRInstruction(opcode::move_result_for_invoke(split)))
            ->set_dest(direct->reg));
    return std::nullopt;
  }
  const auto& array = std::get<ReturnArray>(ret);
  const auto access = array_access(array.element);
  const bool wide_array = type::is_wide_type(array.element);
  reg_t arr = cfg.allocate_temp();
  launchpad->push_back(
      (new IRInstruction(OPCODE_MOVE_RESULT_OBJECT))->set_dest(arr));
  // One reusable index temp, as on the split side.
  reg_t idx = cfg.allocate_temp();
  for (size_t j = 0; j < array.elements.size(); j++) {
    reg_t dst = array.elements[j].value.reg;
    // A boxed element is loaded into a temp, which is cast to its wrapper and
    // unboxed into the result register.
    const bool box = array.elements[j].unpack == Unpack::Box;
    const reg_t loaded = box ? cfg.allocate_temp() : dst;
    launchpad->push_back((new IRInstruction(OPCODE_CONST))
                             ->set_dest(idx)
                             ->set_literal(static_cast<int32_t>(j)));
    if (wide_array) {
      // aget-wide into the result register PAIR; the high half must be within
      // registers_size.
      cfg.set_registers_size(std::max(cfg.get_registers_size(), dst + 2));
    }
    launchpad->push_back(
        (new IRInstruction(access.get))->set_src(0, arr)->set_src(1, idx));
    launchpad->push_back(
        (new IRInstruction(access.get_result))->set_dest(loaded));
    if (array.elements[j].unpack == Unpack::Cast) {
      launchpad->push_back(
          (new IRInstruction(OPCODE_CHECK_CAST))
              ->set_type(const_cast<DexType*>(array.elements[j].value.type))
              ->set_src(0, dst));
      launchpad->push_back(
          (new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))
              ->set_dest(dst));
    }
    if (box) {
      emit_unbox(launchpad, loaded, dst, array.elements[j].value.type);
    }
  }
  return std::nullopt;
}

// Type-checks a split as soon as it is built, while its CFG is built. A
// malformed split, such as one with a parameter type its uses do not accept,
// then fails HERE and names the offending method. Otherwise it would surface
// only after the pass: in a later type check, or, in a debug build where
// register kinds conflict, as a RegAlloc "Type violation" assert
// (Interference.cpp) whose only context is a dump of the whole CFG. This is an
// assertion: it never decides what is split.
//
// Checking every split is real work. It is accepted because the failure it
// catches is otherwise near-impossible to diagnose. Input that ART rejects can
// give a split that fails it.
//
// It is the per-method check PassManager runs between passes, with the
// build's own settings, so it rejects nothing that check accepts. That
// includes PassManager's constructor rule: from API 21 on, ART lets a
// superclass's `<init>` initialize a `new-instance`, as constructor inlining
// leaves it in a host and so in the host's splits.
//
// Where the build does not type-check after the pass that builds the split,
// the caller passes nullopt and the check is skipped.
void assert_type_consistent(
    DexMethod* split_method,
    const std::optional<IRTypeCheckerConfig>& type_checker_config) {
  if (!type_checker_config) {
    return;
  }
  auto checker = make_ir_type_checker(split_method, *type_checker_config,
                                      /* validate_access */ false,
                                      /* check_no_overwrite_this */ false);
  checker.run();
  always_assert_log(checker.good(),
                    "split %s is not type-consistent at emission: %s",
                    SHOW(split_method), checker.what().c_str());
}

} // namespace

// Builds the split method for a region candidate: a single region (one
// closure, no dispatcher) that either continues at one block or returns the
// index of the exit it left by, or a switch group: cold cases of one switch,
// dispatched in the split by a copy of that switch. A switch group's cases
// continue at one shared block or each at its own.
//
// Both are built by deep_copy and trim. Cloning the WHOLE source method brings
// DexPositions, SourceBlocks and try/catch markers across with their parent
// chains remapped. The trim keeps only the union of the case blocks, plus the
// copied switch for a switch group. Every region-exit edge goes to a fresh
// return block, and the fresh entry goes to the case body or bodies. After
// trimming, no copied case block has any edge into the cloned continuation,
// so nothing runs twice.
SplitMethod SplitMethod::create_region_split(
    const SplittableClosure& splittable_closure,
    DexType* target_type,
    const DexString* split_name,
    const std::vector<const DexType*>& arg_types,
    const std::optional<IRTypeCheckerConfig>& type_checker_config,
    RegionEmission region) {
  const auto& plan = *region.plan;
  const auto& closures = splittable_closure.closures;
  // The host switch a switch group's cases branch from; its copy in the split
  // becomes the dispatcher. Null for a single region.
  auto* switch_block = splittable_closure.switch_block;
  auto* method = splittable_closure.method_closures->method;

  // `deep_copy` clears the destination, so new (entry/return) blocks are built
  // after it.
  auto split_code = clone_host_cfg(method);
  auto& split_cfg = split_code->cfg();

  // The union of every case's blocks, by stable block id (ids survive
  // `deep_copy`).
  const RegionMembers members(closures);

  // List the copied blocks to discard: every block outside the region and a
  // switch group's switch, such as the hot prefix, the continuation, other
  // cases and the original entry and exit. Take the list BEFORE creating the
  // new entry and return blocks, so those are not on it.
  std::vector<cfg::Block*> to_remove;
  for (auto* b : split_cfg.blocks()) {
    if (!members.contains(b->id()) &&
        (switch_block == nullptr || b->id() != switch_block->id())) {
      to_remove.push_back(b);
    }
  }

  // SourceBlocks for the blocks synthesized below. They are applied once
  // `split_method` exists: `clone_as_synthetic` wants it as the `src` ref, and
  // it is not created until the CFG is finished. Each entry pairs a synthesized
  // block with the donor block whose SourceBlock it is modeled on.
  std::vector<std::pair<cfg::Block*, cfg::Block*>> pending_source_blocks;

  // Point every edge that leaves the region at a fresh return block. The edges
  // that leave one block for the continuation share one: their return, its
  // line and its SourceBlock all come from that block, so separate blocks
  // would be identical. An `if` whose arms both exit then branches to one
  // block, and the switch keys that exit share one. `exit_sites` fixes the
  // order, so the new blocks' ids are
  // deterministic. `set_edge_target` keeps the edge's type and case key, so a
  // branch edge that stays in the region is untouched while an exiting one now
  // returns.
  // In a multi-exit region, each new block returns the index of the exit its
  // edges leave by: the index of their target among the continuations
  // (`region.exits`, read from the current CFG). The call block branches on
  // that value.
  UnorderedMap<cfg::BlockId, int32_t> exit_index;
  const auto* multi = std::get_if<MultiExits>(&region.exits);
  if (multi != nullptr) {
    for (size_t i = 0; i < multi->targets.size(); i++) {
      exit_index.emplace(multi->targets[i]->id(), static_cast<int32_t>(i));
    }
  }
  for (const auto& edges : members.in(split_cfg).exit_sites()) {
    ReturnSite site{.kind = ReturnKind::Live};
    if (multi != nullptr) {
      site =
          ReturnSite{.kind = ReturnKind::Selector,
                     .selector = exit_index.at(edges.front()->target()->id())};
    }
    auto* from = edges.front()->src();
    auto* rb = emit_return_block(split_cfg, plan, site, from, from,
                                 pending_source_blocks);
    for (auto* e : edges) {
      split_cfg.set_edge_target(e, rb);
    }
  }

  // Entry block: load-param for each typed arg; const-def synthesis for args
  // without a type (mirrors suffix path). The switch selector, if any, is among
  // the args, so the dispatcher below reads it.
  auto* split_entry_block =
      create_split_entry_block(split_cfg, splittable_closure);

  // Dispatch from the entry to the case body or bodies. The call block's
  // SourceBlock is modeled on the region head's. For a switch group that is
  // the front member's head, just as a single region's call block is modeled
  // on its own head.
  cfg::Block* launchpad_template = closures.front()->target;
  std::optional<SplitDispatcher> dispatcher;
  if (switch_block != nullptr) {
    // Switch group: a copy of the hot switch dispatches on the selector to
    // the case heads. The host sends only the grouped heads' edges into the
    // call block, so an ungrouped case key never reaches this split and its
    // branch edge is dead. Deleting that edge, rather than retargeting it,
    // also drops the key from the copied switch's payload table. The payload
    // table is real dex: data on the switch, which DedupBlocks cannot fold.
    dispatcher = make_split_dispatcher(split_cfg, splittable_closure);
    // An ungrouped default edge goes to a block that returns a dummy value.
    // That block takes its line from the copied dispatcher and its SourceBlock
    // from the ORIGINAL switch, since `strip_dispatcher` removed the copy's.
    if (dispatcher->ungrouped_default != nullptr) {
      split_cfg.set_edge_target(
          dispatcher->ungrouped_default,
          emit_return_block(
              split_cfg, plan, ReturnSite{.kind = ReturnKind::Dummy},
              dispatcher->block, switch_block, pending_source_blocks));
    }
    split_cfg.add_edge(split_entry_block, dispatcher->block, cfg::EDGE_GOTO);
  } else {
    // Solo: goto the copy of the true region HEAD (`closures.front()->target`),
    // NOT `members.blocks().front()` (the lowest-id block need not be the
    // head).
    split_cfg.add_edge(split_entry_block,
                       split_cfg.get_block(launchpad_template->id()),
                       cfg::EDGE_GOTO);
  }

  // Drop the cloned hot prefix + continuation + other blocks. After the edge
  // redirection above, nothing in the region references them; `remove_blocks`
  // frees their edges, clears a dangling entry/exit, and re-parents dangling
  // positions.
  split_cfg.remove_blocks(to_remove);
  // The host's exit block can be a region block: when a method's only exit is
  // an uncaught `throw`, it is that throw block, and a region with several
  // exits may take it in. The split's exits are its own, so whoever needs its
  // exit block calculates it again.
  split_cfg.reset_exit_block();

  auto* split_method = make_split_method(
      target_type, split_name, get_split_proto(splittable_closure, arg_types),
      std::move(split_code));
  // The entry block is synthesized and carries no position. Give it the
  // synthetic entry position that `InstructionSequenceOutliner` gives the
  // methods it creates, right after the load-params.
  {
    auto& emitted_cfg = split_method->get_code()->cfg();
    auto* entry = emitted_cfg.entry_block();
    emitted_cfg.insert_before(
        entry, entry->get_first_non_param_loading_insn(),
        DexPosition::make_synthetic_entry_position(split_method));
  }
  // The entry block runs whenever the split is called, as the launchpad that
  // calls it does, so it carries the launchpad's source block, as the entry
  // block of a suffix split does.
  if (auto sb = g_redex->disable_violation_fixes
                    ? nullptr
                    : make_synthetic_sb(launchpad_template, split_method,
                                        splittable_closure.hot_split_kind)) {
    split_entry_block->insert_before(split_entry_block->end(), std::move(sb));
  }
  // Give the synthesized blocks SourceBlocks now that `split_method` can be
  // named as the `src` ref.
  if (dispatcher) {
    dispatcher->seed_source_block(splittable_closure, split_method);
  }
  for (const auto& [rb, donor] : pending_source_blocks) {
    if (source_blocks::get_first_source_block(rb) != nullptr) {
      continue;
    }
    auto sb = make_synthetic_sb(donor, split_method,
                                splittable_closure.hot_split_kind);
    if (sb == nullptr) {
      continue;
    }
    rb->insert_before(source_blocks::find_first_block_insert_point(rb),
                      std::move(sb));
  }

  auto launchpad_sb = make_synthetic_sb(launchpad_template, method,
                                        splittable_closure.hot_split_kind);

  assert_type_consistent(split_method, type_checker_config);

  return SplitMethod{splittable_closure, split_method, launchpad_template,
                     std::move(launchpad_sb), std::move(region)};
}

SplitMethod SplitMethod::create(
    const SplittableClosure& splittable_closure,
    DexType* target_type,
    const DexString* split_name,
    const std::vector<const DexType*>& arg_types,
    const std::optional<IRTypeCheckerConfig>& type_checker_config,
    std::optional<RegionEmission> region) {
  always_assert(region.has_value() == splittable_closure.is_region());
  // Region splits use their own builder, which deep-copies the method and
  // trims to the region's blocks -- see `create_region_split`.
  if (region) {
    return create_region_split(splittable_closure, target_type, split_name,
                               arg_types, type_checker_config,
                               std::move(*region));
  }

  auto* method = splittable_closure.method_closures->method;
  auto split_code = clone_host_cfg(method);
  auto& split_cfg = split_code->cfg();
  auto* split_entry_block =
      create_split_entry_block(split_cfg, splittable_closure);
  always_assert(!splittable_closure.closures.empty());
  cfg::Block* launchpad_template = splittable_closure.closures.front()->target;
  cfg::Block* split_landingpad;
  std::optional<SplitDispatcher> dispatcher;
  if (splittable_closure.closures.size() == 1) {
    always_assert(!splittable_closure.switch_block);
    split_landingpad = split_cfg.get_block(launchpad_template->id());
  } else {
    always_assert(splittable_closure.switch_block);
    dispatcher = make_split_dispatcher(split_cfg, splittable_closure);
    if (dispatcher->ungrouped_default != nullptr) {
      split_cfg.delete_edge(dispatcher->ungrouped_default);
    }
    split_landingpad = dispatcher->block;
  }
  split_cfg.add_edge(split_entry_block, split_landingpad, cfg::EDGE_GOTO);

  auto* split_method = make_split_method(
      target_type, split_name, get_split_proto(splittable_closure, arg_types),
      std::move(split_code));

  // The entry block runs whenever the split is called, as the launchpad that
  // calls it does, so it carries the launchpad's source block. Without one,
  // `source_blocks::is_not_cold` reads it as unprofiled, and the inliner then
  // treats the whole split as not cold and refuses to fold cold callees into
  // it.
  if (auto sb = g_redex->disable_violation_fixes
                    ? nullptr
                    : make_synthetic_sb(launchpad_template, split_method,
                                        splittable_closure.hot_split_kind)) {
    split_entry_block->insert_before(split_entry_block->end(), std::move(sb));
  }
  // When splitting many cases out of a switch, we keep the positions of the
  // switch block, but not the source-block, so we insert a synthetic one here.
  if (dispatcher) {
    dispatcher->seed_source_block(splittable_closure, split_method);
  }
  // TODO: (Un)scale all source blocks in split method

  // The copy keeps every block of the host, including its parameter loads,
  // which the split never reaches. Removed now, they cannot fail the type
  // check.
  split_method->get_code()->cfg().remove_unreachable_blocks();
  assert_type_consistent(split_method, type_checker_config);

  return SplitMethod{splittable_closure, split_method, launchpad_template,
                     make_synthetic_sb(launchpad_template, method,
                                       splittable_closure.hot_split_kind),
                     std::nullopt};
}

void SplitMethod::add_to_target() {
  type_class(m_new_method->get_class())->add_method(m_new_method);
}

void SplitMethod::apply_code_changes() {
  auto* method = m_splittable_closure.method_closures->method;
  auto* proto = method->get_proto();
  auto* code = method->get_code();
  auto& cfg = code->cfg();
  const auto& args = m_splittable_closure.args;

  // A switch group whose cases return no value and continue at different
  // blocks gets one call block for each continuation: `invoke <split>; goto`
  // that continuation. Every switch edge into a case that continues there
  // goes to that call block, as `split_net_saving` charges. The invoke passes
  // the switch selector, which is already among `args`. Each continuation
  // comes from the current CFG (`m_region->exits`), never from the blocks
  // discovery recorded: an earlier split in the same method may have
  // redirected a case's exit, and a call block wired to the stale block would
  // bring back code meant to stay evicted.
  const auto* per_case =
      m_region ? std::get_if<PerCaseExits>(&m_region->exits) : nullptr;
  if (per_case != nullptr) {
    // No `emit_unpack`: `RegionPlan::make` builds per-case exits only for a
    // split that returns void.
    always_assert(std::holds_alternative<ReturnVoid>(m_region->plan->ret()));
    // The call block of each continuation, made at the first edge that needs
    // it, with that edge's case head as its SourceBlock donor.
    UnorderedMap<cfg::Block*, cfg::Block*> launchpad_of_rejoin;
    edit_host_switch(
        cfg, m_splittable_closure.switch_block,
        m_region->plan->host_switch_edit(), m_splittable_closure.grouped_heads,
        [&](const cfg::Edge* e) -> cfg::Block* {
          auto it = per_case->by_head.find(e->target()->id());
          always_assert(it != per_case->by_head.end());
          auto*& lp = launchpad_of_rejoin[it->second];
          if (lp == nullptr) {
            lp = make_launchpad(
                cfg, method, m_new_method, args,
                make_synthetic_sb(e->target(), method,
                                  m_splittable_closure.hot_split_kind));
            cfg.add_edge(lp, it->second, cfg::EDGE_GOTO);
          }
          return lp;
        });
    normalize_shared_source_blocks(m_splittable_closure, cfg,
                                   m_new_method->get_code()->cfg());
    return;
  }

  auto* launchpad = make_launchpad(cfg, method, m_new_method, args,
                                   std::move(m_launchpad_sb));
  // A split taking several cases of a switch gets the switch's edges into its
  // case heads; one taking a single block gets every predecessor of that
  // block.
  const auto edit = m_region ? m_region->plan->host_switch_edit()
                    : m_splittable_closure.switch_block != nullptr
                        ? HostSwitchEdit::DeleteGrouped
                        : HostSwitchEdit::None;
  if (edit != HostSwitchEdit::None) {
    edit_host_switch(cfg, m_splittable_closure.switch_block, edit,
                     m_splittable_closure.grouped_heads,
                     [&](const cfg::Edge*) { return launchpad; });
  } else {
    auto copy = m_launchpad_template->preds();
    for (auto* e : copy) {
      cfg.set_edge_target(e, launchpad);
    }
  }
  if (m_region) {
    // Region call block: store the split's results into the host's registers,
    // then jump to the continuation(s) so the original method continues its
    // hot tail.
    auto sel = emit_unpack(cfg, launchpad, *m_region->plan, m_new_method);
    if (const auto* multi = std::get_if<MultiExits>(&m_region->exits)) {
      // Dispatch on the exit index: the split returns i when it leaves for
      // exits[i], the i-th exit target in the current CFG. `create_branch`
      // inserts the if/switch and wires the branch/goto edges.
      always_assert(sel.has_value());
      const auto& exits = multi->targets;
      always_assert(exits.size() >= 2);
      if (exits.size() == 2) {
        // if-eqz sel: selector 0 -> exits[0] (true arm); else -> exits[1].
        cfg.create_branch(launchpad,
                          (new IRInstruction(OPCODE_IF_EQZ))->set_src(0, *sel),
                          /*fls=*/exits[1], /*tru=*/exits[0]);
      } else {
        // switch on sel: case i -> exits[i] for i in [0, n-2]; the last
        // selector value (n-1) falls through the default edge to exits[n-1].
        std::vector<std::pair<int32_t, cfg::Block*>> cases;
        cases.reserve(exits.size() - 1);
        for (size_t ci = 0; ci + 1 < exits.size(); ci++) {
          cases.emplace_back(static_cast<int32_t>(ci), exits[ci]);
        }
        cfg.create_branch(launchpad,
                          (new IRInstruction(OPCODE_SWITCH))->set_src(0, *sel),
                          /*goto_block=*/exits.back(), cases);
      }
    } else {
      cfg.add_edge(launchpad, std::get<SharedExit>(m_region->exits).target,
                   cfg::EDGE_GOTO);
    }
  } else if (proto->is_void()) {
    launchpad->push_back(new IRInstruction(OPCODE_RETURN_VOID));
  } else {
    auto* rtype = proto->get_rtype();
    reg_t min_registers_size = type::is_wide_type(rtype) ? 2 : 1;
    cfg.set_registers_size(
        std::max(cfg.get_registers_size(), min_registers_size));
    launchpad->push_back(
        (new IRInstruction(opcode::move_result_for_invoke(m_new_method)))
            ->set_dest(0));
    launchpad->push_back(
        (new IRInstruction(opcode::return_opcode(rtype)))->set_src(0, 0));
  }
  normalize_shared_source_blocks(m_splittable_closure, cfg,
                                 m_new_method->get_code()->cfg());
}

void split_methods_in_stores(
    DexStoresVector& stores,
    const SplitEnvironment& env,
    const Config& config,
    Stats* stats,
    const std::string& name_infix,
    InsertOnlyConcurrentSet<const DexMethod*>* concurrent_hot_methods,
    InsertOnlyConcurrentMap<DexMethod*, DexMethod*>*
        concurrent_new_hot_split_methods,
    InsertOnlyConcurrentMap<DexMethod*, size_t>*
        concurrent_splittable_no_optimizations_methods) {
  SplitRun run(stores, env.min_sdk, env.create_init_class_insns,
               env.reserved_mrefs, env.reserved_trefs, env.type_checker_config);
  const auto& scope = run.scope();

  ConcurrentSet<DexMethod*> methods;

  auto is_excluded = [&](DexMethod* method) {
    if (!config.split_clinits && method::is_clinit(method)) {
      return true;
    }
    auto name = method->get_deobfuscated_name_or_empty();
    for (const auto& prefix : config.excluded_prefices) {
      if (name.substr(0, prefix.size()) == prefix) {
        return true;
      }
    }
    return false;
  };
  walk::parallel::code(scope, [&](DexMethod* method, IRCode&) {
    if (is_excluded(method) || has_load_library_call(method)) {
      stats->excluded_methods++;
      return;
    }
    methods.insert(method);
  });

  size_t iteration{0};
  while (!methods.empty() && iteration < config.max_iteration) {
    TRACE(MS, 2, "=== iteration[%zu]", iteration);
    stats->iterations = iteration;
    Timer t("iteration " + std::to_string(iteration++));
    auto splittable_closures = select_splittable_closures_based_on_costs(
        methods, config, env.store_ref_checkers, concurrent_hot_methods,
        concurrent_splittable_no_optimizations_methods, *stats);
    auto split_count_before = stats->added_methods.size();
    methods =
        run.split(config.fix_new_hot_split_registration, splittable_closures,
                  name_infix, stats, concurrent_hot_methods,
                  concurrent_new_hot_split_methods)
            .revisit;
    TRACE(MS, 1, "[%zu] Split out %zu methods", iteration,
          stats->added_methods.size() - split_count_before);
  }
  stats->iterations = iteration;
  walk::code(scope, [&](DexMethod* method, IRCode&) {
    method->rstate.reset_too_large_for_inlining_into();
  });
}

SplitEnvironment make_split_environment(const DexStoresVector& stores,
                                        ConfigFiles& conf,
                                        PassManager& mgr,
                                        const std::string& pass_name) {
  auto reserved = interdex::get_interdex_reserved_refs(mgr);
  int32_t min_sdk = mgr.get_redex_options().min_sdk;
  auto type_checker_config =
      *conf.get_global_config().get_config_by_name<IRTypeCheckerConfig>(
          "ir_type_checker");
  type_checker_config.input_dex_version =
      mgr.get_redex_options().input_dex_version;
  const api::AndroidSDK* min_sdk_api{nullptr};
  if (conf.get_android_sdk_api_file(min_sdk)) {
    min_sdk_api = &conf.get_android_sdk_api(min_sdk);
  } else {
    mgr.incr_metric("min_sdk_no_file", 1);
  }
  return SplitEnvironment{
      min_sdk,
      StoreRefCheckers(stores, conf.normal_primary_dex(), min_sdk_api),
      conf.create_init_class_insns(),
      reserved.mrefs,
      reserved.trefs,
      split_type_checker_config(type_checker_config, pass_name),
  };
}

std::optional<IRTypeCheckerConfig> split_type_checker_config(
    const IRTypeCheckerConfig& build_config, const std::string& pass_name) {
  if (!build_config.runs_after_pass(pass_name)) {
    return std::nullopt;
  }
  return build_config;
}

SelectedSplits split_selected_closures(
    DexStoresVector& stores,
    const SplitEnvironment& env,
    const ConcurrentMap<DexType*, std::vector<SplittableClosure>>&
        splittable_closures,
    const std::string& name_infix,
    method_profiles::MethodProfiles& method_profiles,
    Stats* stats) {
  SplitRun run(stores, env.min_sdk, env.create_init_class_insns,
               env.reserved_mrefs, env.reserved_trefs, env.type_checker_config);
  InsertOnlyConcurrentMap<DexMethod*, DexMethod*>
      concurrent_new_hot_split_methods;
  // The flag only matters with a hot-method set.
  auto result = run.split(/* fix_new_hot_split_registration */ false,
                          splittable_closures, name_infix, stats,
                          /* concurrent_hot_methods */ nullptr,
                          &concurrent_new_hot_split_methods);
  return SelectedSplits{
      std::move(result.split),
      derive_hot_split_profiles(method_profiles,
                                concurrent_new_hot_split_methods),
  };
}

size_t derive_hot_split_profiles(
    method_profiles::MethodProfiles& method_profiles,
    const InsertOnlyConcurrentMap<DexMethod*, DexMethod*>&
        concurrent_new_hot_split_methods) {
  size_t derived_method_profile_stats{0};
  for (auto [new_method, root_method] :
       UnorderedIterable(concurrent_new_hot_split_methods)) {
    derived_method_profile_stats +=
        method_profiles.derive_stats(new_method, {root_method});
  }
  return derived_method_profile_stats;
}

} // namespace method_splitting_impl
