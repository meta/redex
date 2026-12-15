/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "RemoveUnreachable.h"

#include <atomic>
#include <fstream>
#include <set>

#include "ConfigFiles.h"
#include "Debug.h"
#include "DexUtil.h"
#include "IOUtil.h"
#include "InitClassesWithSideEffects.h"
#include "LocalDce.h"
#include "MethodOverrideGraph.h"
#include "PassManager.h"
#include "Show.h"
#include "Timer.h"
#include "Trace.h"
#include "Walkers.h"

bool RemoveUnreachablePassBase::s_emit_graph_on_last_run{false};
bool RemoveUnreachablePassBase::s_emit_removed_graph_on_run{false};
bool RemoveUnreachablePassBase::s_emit_removed_graph_on_last_run{false};
size_t RemoveUnreachablePassBase::s_all_reachability_runs{0};
size_t RemoveUnreachablePassBase::s_all_reachability_run{0};

namespace {
const std::string UNREACHABLE_SYMBOLS_FILENAME =
    "redex-unreachable-removed-symbols.txt";
const std::string REMOVED_SYMBOLS_REFERENCES_FILENAME =
    "redex-unreachable-removed-symbols-references.txt";
const std::string REMOVED_REACHABILITY_GRAPH_FILENAME =
    "redex-removed-reachability-graph";
const std::string RMU_PASS_NAME = "RemoveUnreachablePass";

/*
 * Counts members the marker kept inside classes it did not. `sweep` deletes
 * them along with their class, so they belong in the removed graph; this
 * quantifies how often that rule actually does any work.
 */
size_t count_marked_members_of_removed_classes(
    const Scope& scope, const reachability::ReachableObjects& reachables) {
  std::atomic<size_t> count{0};
  walk::parallel::classes(scope, [&](DexClass* cls) {
    if (reachables.marked_unsafe(cls)) {
      return;
    }
    size_t local = 0;
    for (auto* field : cls->get_all_fields()) {
      if (reachables.marked_unsafe(field)) {
        local++;
      }
    }
    for (auto* method : cls->get_all_methods()) {
      if (reachables.marked_unsafe(method)) {
        local++;
      }
    }
    count += local;
  });
  return count.load();
}

void root_metrics(DexStoresVector& stores, PassManager& pm) {
  auto scope = build_class_scope(stores);
  std::atomic<size_t> root_classes{0};
  std::atomic<size_t> root_methods{0};
  std::atomic<size_t> root_fields{0};

  walk::parallel::classes(scope, [&](const DexClass* cls) {
    if (root(cls)) {
      root_classes++;
    }

    for (auto const& f : cls->get_ifields()) {
      if (root(f)) {
        root_fields++;
      }
    }
    for (auto const& f : cls->get_sfields()) {
      if (root(f)) {
        root_fields++;
      }
    }

    for (auto const& m : cls->get_dmethods()) {
      if (root(m)) {
        root_methods++;
      }
    }
    for (auto const& m : cls->get_dmethods()) {
      if (root(m)) {
        root_methods++;
      }
    }
  });
  pm.set_metric("root_classes", root_classes.load());
  pm.set_metric("root_methods", root_methods.load());
  pm.set_metric("root_fields", root_fields.load());
}

using ConcurrentReferencesMap =
    ConcurrentMap<std::string, UnorderedSet<std::string>>;

template <class Container>
void update_references(Container& c, UnorderedSet<std::string>& references) {
  for (auto& x : UnorderedIterable(c)) {
    references.insert(show_deobfuscated(x));
  }
}

template <class Container>
void gather_references(const reachability::ReachableObjects& reachables,
                       Container* c,
                       ConcurrentReferencesMap& references) {
  auto p = [&](const auto& m) {
    return static_cast<bool>(reachables.marked_unsafe(m) != 0);
  };
  const auto it = std::partition(c->begin(), c->end(), p);

  for (auto elem = it; elem != c->end(); elem++) {
    UnorderedSet<std::string> current_references;

    UnorderedSet<DexMethodRef*> mrefs;
    (*elem)->gather_methods(mrefs);

    UnorderedSet<DexFieldRef*> frefs;
    (*elem)->gather_fields(frefs);

    UnorderedSet<const DexType*> trefs;
    (*elem)->gather_types(trefs);

    update_references(mrefs, current_references);
    update_references(frefs, current_references);
    update_references(trefs, current_references);
    references.emplace(show_deobfuscated(*elem), current_references);
  }
}

void gather_references_from_removed_symbols(
    const DexStoresVector& stores,
    const reachability::ReachableObjects& reachables,
    ConcurrentReferencesMap& references) {
  for (auto& dex : DexStoreClassesIterator(stores)) {
    gather_references(reachables, &dex, references);
    walk::parallel::classes(dex, [&](DexClass* cls) {
      gather_references(reachables, &cls->get_ifields(), references);
      gather_references(reachables, &cls->get_sfields(), references);
      gather_references(reachables, &cls->get_dmethods(), references);
      gather_references(reachables, &cls->get_vmethods(), references);
    });
  }
}

void write_out_removed_symbols_references(
    const std::string& filepath,
    const ConcurrentSet<std::string>& removed_symbols,
    const ConcurrentReferencesMap& references) {
  std::fstream out(filepath, std::ios_base::app);
  if (!out.is_open()) {
    fprintf(stderr,
            "Unable to write the removed symbols references into file %s\n",
            filepath.c_str());
    return;
  }
  TRACE(RMU, 4, "Writing %zu removed symbols references to %s",
        removed_symbols.size(), filepath.c_str());

  struct StringPtrComparator {
    bool operator()(const std::string* s1, const std::string* s2) const {
      return *s1 < *s2;
    }
  };
  std::set<const std::string*, StringPtrComparator> sorted;
  unordered_transform(removed_symbols,
                      std::inserter(sorted, sorted.end()),
                      [](const std::string& s) { return &s; });

  UnorderedMap<std::string, UnorderedSet<std::string>> referenced_to_references;
  for (const auto& pair : UnorderedIterable(references)) {
    for (const auto& elem : UnorderedIterable(pair.second)) {
      referenced_to_references[elem].emplace(pair.first);
    }
  }

  for (const auto* s_ptr : sorted) {
    if (referenced_to_references.count(*s_ptr) == 0) {
      continue;
    }

    out << *s_ptr << '\n';
    for (const auto& ref :
         UnorderedIterable(referenced_to_references.at(*s_ptr))) {
      out << "\t" << ref << '\n';
    }
  }
}

} // namespace

namespace mog = method_override_graph;

reachability::ObjectCounts RemoveUnreachablePassBase::before_metrics(
    DexStoresVector& stores, PassManager& pm) {
  reachability::ObjectCounts before = reachability::count_objects(stores);
  TRACE(RMU, 1, "before: %zu classes, %zu fields, %zu methods",
        before.num_classes, before.num_fields, before.num_methods);
  pm.set_metric("before.num_classes", before.num_classes);
  pm.set_metric("before.num_fields", before.num_fields);
  pm.set_metric("before.num_methods", before.num_methods);
  return before;
}

void RemoveUnreachablePassBase::bind_config() {
  bind("ignore_string_literals", {}, m_ignore_sets.string_literals,
       "Skips class-name scanning of strings in the methods of the "
       "listed classes, even in methods that call `Class.forName`. Use it "
       "when those strings look like class names but are not used for "
       "reflection.");
  bind("ignore_string_literal_annos", {}, m_ignore_sets.string_literal_annos,
       "List annotation descriptors, such as "
       "`Lcom/example/NoReflection;`, to skip the class-name scan for "
       "strings in methods of classes carrying those annotations. This "
       "also skips strings in method and parameter annotations.");
  bind("keep_class_in_string", true, m_ignore_sets.keep_class_in_string,
       "Treats strings in method code that spell a class's Java name, "
       "such as `\"com.example.Foo\"`, as references that keep that class; "
       "an array name such as `\"[Lcom.example.Foo;\"` keeps its element "
       "class. When off, only methods that call `Class.forName`, with or "
       "without a class loader, are scanned; `ignore_string_literals` and "
       "`ignore_string_literal_annos` exempt classes either way.");
  bind("emit_graph_on_run", std::optional<uint32_t>{}, m_emit_graph_on_run,
       "Writes the `reachability-graph` and `method-override-graph` "
       "metafiles on the given occurrence of this pass in the pass list, "
       "counting from 1. Recording the graph makes that run slower and "
       "use more memory.");
  bool emit_on_last{false};
  bind("emit_graph_on_last_run", emit_on_last, emit_on_last,
       "Writes the `reachability-graph` and `method-override-graph` "
       "metafiles, which help explain why code was kept, during the last "
       "unreachable-code removal pass in the pass list. Setting it on "
       "any one of those passes selects that last run. Recording the "
       "graph makes that run slower and use more memory.");
  bind("emit_removed_graph_on_run",
       std::optional<uint32_t>{},
       m_emit_removed_graph_on_run,
       "Write a reachability-style graph of the symbols removed by the given "
       "1-based repeat of this pass to the redex-removed-reachability-graph "
       "metafile. Roots of that graph are the removed symbols with no "
       "incoming edges. Mutually exclusive with "
       "emit_removed_graph_on_last_run: the graph has a single metafile that "
       "cannot be appended to.");
  bool emit_removed_on_last{false};
  bind("emit_removed_graph_on_last_run",
       emit_removed_on_last,
       emit_removed_on_last,
       "Like emit_removed_graph_on_run, but selects the last run of any "
       "reachability pass instead of a fixed repeat. Mutually exclusive "
       "with emit_removed_graph_on_run.");
  bind("always_emit_unreachable_symbols",
       false,
       m_always_emit_unreachable_symbols,
       "Appends a removal report to "
       "`redex-unreachable-removed-symbols.txt` on each run of this "
       "pass. By default, only the first run of `RemoveUnreachablePass` "
       "writes to that file.");
  // This config allows unused constructors without argument to be removed.
  // This is only used for testing in microbenchmarks.
  bind("remove_no_argument_constructors",
       false,
       m_remove_no_argument_constructors,
       "Stops `RemoveUnreachablePass` from automatically keeping "
       "no-argument constructors of reachable classes. Constructors "
       "still needed by code or protected by keep rules can survive; "
       "leave this off if your app relies on reflective construction "
       "without a keep rule. `TypeAnalysisAwareRemoveUnreachablePass` "
       "ignores it.");
  bind("output_full_removed_symbols", false, m_output_full_removed_symbols,
       "When a whole class is removed, also lists each of its methods in "
       "the removed-symbols metafile, instead of only the class. It only "
       "matters for runs that write that file (see "
       "`always_emit_unreachable_symbols`).");
  bind("relaxed_keep_class_members", false, m_relaxed_keep_class_members,
       "The following conditions on member keep rules apply only when no rule "
       "keeps the class itself; interfaces and annotation types are exempt. "
       "For an instance field or virtual method, a member keep rule takes "
       "effect only if the class may be instantiated or is referenced "
       "dynamically. Constructors, static methods and private methods have a "
       "stricter rule: if the method has a body, its keep rule takes effect "
       "only if the class is referenced dynamically. `C.class` counts; "
       "`o instanceof C` does not. Static initializers are not affected. If "
       "only code Redex "
       "does not see, such as native code, creates instances and no code "
       "references the class dynamically, keep the class itself. The option "
       "also stops keeping instance fields just because they are volatile.");
  bind("prune_uninstantiable_insns", false, m_prune_uninstantiable_insns,
       "When Redex finds a class cannot have instances, instance calls "
       "and field accesses on it can throw immediately, and "
       "`instance-of` tests can become `false`. Reachability can then "
       "skip code that would only run after those calls or accesses "
       "return normally, allowing more unused code to be deleted.");
  bind("prune_uncallable_instance_method_bodies",
       false,
       m_prune_uncallable_instance_method_bodies,
       "Replaces eligible instance-method bodies with a throw when Redex "
       "finds they cannot be called, even if the methods themselves must "
       "stay. Bodies are only replaced when `prune_uninstantiable_insns` "
       "or `throw_propagation` is also set; with "
       "`prune_uninstantiable_insns`, reachability also skips those "
       "bodies.");
  bind("prune_uncallable_virtual_methods",
       false,
       m_prune_uncallable_virtual_methods,
       "Can delete uncallable overrides and redirect their references to "
       "inherited methods, or make an uncallable virtual method and its "
       "class abstract. In other cases, the pass can replace just the "
       "method's body with a throw.");
  bind("prune_unreferenced_interfaces", false, m_prune_unreferenced_interfaces,
       "A reachable class no longer keeps an interface just by "
       "implementing it. If the interface is removed, Redex updates the "
       "class to implement any surviving superinterfaces instead.");
  bind("throw_propagation", false, m_throw_propagation,
       "Stops following the normal path after a call that Redex proves "
       "cannot return, so code used only on that path can be removed. "
       "The pass can insert a throw after the call and also enables "
       "rewriting instructions that use classes with no possible "
       "instances.");
  bind("sweep_annotation_elements", false, m_sweep_annotation_elements,
       "Removes any annotation elements that do not match up with marked "
       "methods on annotation classes.");
  // Captured by value: `bind` has already filled these in by the time the
  // callback is created, and the callback outlives this frame.
  after_configuration(
      [emit_on_last, emit_removed_on_last,
       emit_removed_on_run = m_emit_removed_graph_on_run.has_value()]() {
        if (emit_on_last) {
          s_emit_graph_on_last_run = true;
        }
        s_emit_removed_graph_on_run |= emit_removed_on_run;
        s_emit_removed_graph_on_last_run |= emit_removed_on_last;
        // The fields are shared across the derived passes, so the callback that
        // runs last sees every pass's choice, and a conflict spread over two
        // passes is caught as well.
        always_assert_log(
            !(s_emit_removed_graph_on_run && s_emit_removed_graph_on_last_run),
            "emit_removed_graph_on_run and emit_removed_graph_on_last_run are "
            "mutually exclusive: each selects a run that writes the removed "
            "reachability graph, and it has a single metafile that cannot be "
            "appended to. Set one or the other.");
      });
}

bool RemoveUnreachablePassBase::should_emit_this_run(
    const PassManager& pm,
    const std::optional<uint32_t>& on_run,
    bool on_last_run) {
  return (on_run && static_cast<int64_t>(pm.get_current_pass_info()->repeat +
                                         1) == *on_run) ||
         (on_last_run && s_all_reachability_runs == s_all_reachability_run);
}

void RemoveUnreachablePassBase::eval_pass(DexStoresVector& /*stores*/,
                                          ConfigFiles& /*conf*/,
                                          PassManager& /*mgr*/) {
  ++s_all_reachability_runs;
}

void RemoveUnreachablePassBase::run_pass(DexStoresVector& stores,
                                         ConfigFiles& conf,
                                         PassManager& pm) {
  ++s_all_reachability_run;

  // Store names of removed classes and methods
  ConcurrentSet<std::string> removed_symbols;

  auto sweep_code = should_sweep_code();
  auto scope = build_class_scope(stores);
  always_assert(!pm.unreliable_virtual_scopes());
  auto method_override_graph = mog::build_graph(scope);
  std::unique_ptr<init_classes::InitClassesWithSideEffects>
      init_classes_with_side_effects;
  if (sweep_code && !pm.init_class_lowering_has_run()) {
    init_classes_with_side_effects =
        std::make_unique<init_classes::InitClassesWithSideEffects>(
            scope, conf.create_init_class_insns(), method_override_graph.get());
  }

  root_metrics(stores, pm);
  auto before = before_metrics(stores, pm);
  bool emit_graph_this_run =
      should_emit_this_run(pm, m_emit_graph_on_run, s_emit_graph_on_last_run);
  bool emit_removed_graph_this_run = should_emit_this_run(
      pm, m_emit_removed_graph_on_run, s_emit_removed_graph_on_last_run);
  bool output_unreachable_symbols =
      m_always_emit_unreachable_symbols ||
      (pm.get_current_pass_info()->repeat == 0 &&
       pm.get_current_pass_info()->pass->name() == RMU_PASS_NAME);
  TRACE(RMU, 2, "RMU: output unreachable symbols %d",
        output_unreachable_symbols);
  TRACE(RMU, 2, "RMU: remove_no_argument_constructors %d",
        m_remove_no_argument_constructors);
  int num_ignore_check_strings = 0;
  reachability::ReachableAspects reachable_aspects;
  auto reachables = this->compute_reachable_objects(
      scope, *method_override_graph, pm, &num_ignore_check_strings,
      &reachable_aspects, emit_graph_this_run, m_relaxed_keep_class_members,
      m_prune_unreferenced_interfaces, m_prune_uninstantiable_insns,
      m_prune_uncallable_instance_method_bodies, m_throw_propagation,
      m_remove_no_argument_constructors);
  reachability::report(pm, *reachables, reachable_aspects);

  // Both graph dumps have to happen here, ahead of every mutation below.
  // `reanimate_zombie_methods` rewrites zombie method bodies and clears their
  // annotations; `sweep` frees fields outright and clears the annotation set of
  // every swept class; `sweep_annotation_elements` destroys and replaces the
  // annotations of any class whose elements changed. Both graphs hold raw
  // pointers into those objects and render their labels lazily at write time,
  // so dumping later reads freed memory.
  if (emit_graph_this_run) {
    Timer::scope("Writing reachability graph", [&] {
      std::ofstream os;
      open_or_die(conf.metafile("reachability-graph"), &os);
      reachability::dump_graph(os, reachables->retainers_of());
    });
    // The override graph that goes with the reachability graph is the one the
    // marking ran against, which is already built; rebuilding it from the
    // post-sweep scope would describe a different program than its companion.
    Timer::scope("Writing method-override graph", [&] {
      std::ofstream os;
      open_or_die(conf.metafile("method-override-graph"), &os);
      method_override_graph->dump(os);
    });
  }

  if (emit_removed_graph_this_run) {
    auto removed_graph =
        reachability::compute_removed_reachability_graph(scope, *reachables);
    size_t num_edges = 0;
    size_t num_roots = 0;
    for (const auto& entry : UnorderedIterable(removed_graph)) {
      num_edges += entry.second.size();
      if (entry.second.empty()) {
        num_roots++;
      }
    }
    pm.set_metric("removed_graph_nodes", removed_graph.size());
    pm.set_metric("removed_graph_edges", num_edges);
    pm.set_metric("removed_graph_roots", num_roots);
    pm.set_metric("removed_graph_marked_members_of_removed_classes",
                  count_marked_members_of_removed_classes(scope, *reachables));
    Timer::scope("Writing removed reachability graph", [&] {
      std::ofstream os;
      open_or_die(conf.metafile(REMOVED_REACHABILITY_GRAPH_FILENAME), &os);
      reachability::dump_graph(os, removed_graph);
    });
  }

  ConcurrentReferencesMap references;
  if (output_unreachable_symbols && m_emit_removed_symbols_references) {
    // Before actually cleaning things up, keep track, if requested, of
    // references of removed symbols (which, of course, will be from dead code).
    gather_references_from_removed_symbols(stores, *reachables, references);
  }

  reanimate_zombie_methods(reachable_aspects);

  auto abstracted_classes = reachability::mark_classes_abstract(
      stores, *reachables, reachable_aspects);
  pm.incr_metric("abstracted_classes", abstracted_classes.size());
  if (sweep_code) {
    remove_uninstantiables_impl::Stats remove_uninstantiables_stats;
    std::atomic<size_t> throws_inserted{0};
    InsertOnlyConcurrentSet<DexMethod*> affected_methods;
    reachability::sweep_code(stores, m_prune_uncallable_instance_method_bodies,
                             m_prune_uncallable_virtual_methods,
                             reachable_aspects, &remove_uninstantiables_stats,
                             &throws_inserted, &affected_methods);
    remove_uninstantiables_stats.report(pm);
    pm.incr_metric("throws_inserted", (size_t)throws_inserted);
    pm.incr_metric("methods_with_code_changes", affected_methods.size());
    UnorderedSet<DexMethodRef*> pure_methods;
    LocalDce::Stats dce_stats;
    std::mutex dce_stats_mutex;
    workqueue_run<DexMethod*>(
        [&](DexMethod* method) {
          LocalDce dce(init_classes_with_side_effects.get(), pure_methods);
          dce.dce(method->get_code()->cfg(), /* normalize_new_instances */ true,
                  is_static(method), method->get_class());
          auto local_stats = dce.get_stats();
          std::lock_guard<std::mutex> lock(dce_stats_mutex);
          dce_stats += local_stats;
        },
        affected_methods);
    pm.incr_metric("instructions_eliminated_localdce_dead",
                   dce_stats.dead_instruction_count);
    pm.incr_metric("instructions_eliminated_localdce_unreachable",
                   dce_stats.unreachable_instruction_count);
  }
  reachability::sweep(stores, *reachables,
                      output_unreachable_symbols ? &removed_symbols : nullptr,
                      m_output_full_removed_symbols);
  if (m_prune_uncallable_virtual_methods) {
    auto uninstantiables_stats = reachability::sweep_uncallable_virtual_methods(
        stores, reachable_aspects);
    uninstantiables_stats.report(pm);
    {
    }
  }
  if (should_sweep_annotation_elements()) {
    pm.incr_metric(
        "removed_annotation_elements",
        (int64_t)reachability::sweep_annotation_elements(stores, *reachables));
  }

  reachability::ObjectCounts after = reachability::count_objects(stores);
  TRACE(RMU, 1, "after: %zu classes, %zu fields, %zu methods",
        after.num_classes, after.num_fields, after.num_methods);
  pm.incr_metric("num_ignore_check_strings", num_ignore_check_strings);
  pm.incr_metric("classes_removed", before.num_classes - after.num_classes);
  pm.incr_metric("fields_removed", before.num_fields - after.num_fields);
  pm.incr_metric("methods_removed", before.num_methods - after.num_methods);

  if (output_unreachable_symbols) {
    std::string filepath = conf.metafile(UNREACHABLE_SYMBOLS_FILENAME);
    write_out_removed_symbols(filepath, removed_symbols);

    if (m_emit_removed_symbols_references) {
      std::string references_filepath =
          conf.metafile(REMOVED_SYMBOLS_REFERENCES_FILENAME);
      write_out_removed_symbols_references(references_filepath, removed_symbols,
                                           references);
    }
  }
}

void RemoveUnreachablePassBase::write_out_removed_symbols(
    const std::string& filepath,
    const ConcurrentSet<std::string>& removed_symbols) {
  std::fstream out(filepath, std::ios_base::app);
  if (!out.is_open()) {
    fprintf(stderr, "Unable to write the removed symbols into file %s\n",
            filepath.c_str());
    return;
  }
  TRACE(RMU, 4, "Writing %zu removed symbols to %s", removed_symbols.size(),
        filepath.c_str());
  struct StringPtrComparator {
    bool operator()(const std::string* s1, const std::string* s2) const {
      return *s1 < *s2;
    }
  };
  std::set<const std::string*, StringPtrComparator> sorted;
  unordered_transform(removed_symbols,
                      std::inserter(sorted, sorted.end()),
                      [](const std::string& s) { return &s; });
  for (const auto* s_ptr : sorted) {
    out << *s_ptr << '\n';
  }
}

std::unique_ptr<reachability::ReachableObjects>
RemoveUnreachablePass::compute_reachable_objects(
    const Scope& scope,
    const method_override_graph::Graph& method_override_graph,
    PassManager& /* pm */,
    int* num_ignore_check_strings,
    reachability::ReachableAspects* reachable_aspects,
    bool emit_graph_this_run,
    bool relaxed_keep_class_members,
    bool relaxed_keep_interfaces,
    bool cfg_gathering_check_instantiable,
    bool cfg_gathering_check_instance_callable,
    bool cfg_gathering_check_returning,
    bool remove_no_argument_constructors) {
  return reachability::compute_reachable_objects(
      scope, method_override_graph, m_ignore_sets, num_ignore_check_strings,
      reachable_aspects, emit_graph_this_run, relaxed_keep_class_members,
      relaxed_keep_interfaces, cfg_gathering_check_instantiable,
      cfg_gathering_check_instance_callable, cfg_gathering_check_returning,
      false, remove_no_argument_constructors);
}

static RemoveUnreachablePass s_pass;
