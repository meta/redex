/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <utility>

#include "ConstantPropagationRuntimeAssert.h"
#include "ConstantPropagationTransform.h"
#include "ConstantPropagationWholeProgramState.h"
#include "DeterministicContainers.h"
#include "IPConstantPropagationAnalysis.h"
#include "Pass.h"
#include "TypeSystem.h"

namespace constant_propagation {

namespace interprocedural {

class PassImpl : public Pass {
 public:
  struct Config {
    bool include_virtuals{false};
    bool use_multiple_callee_callgraph{false};
    bool create_runtime_asserts{false};
    // The maximum number of times we will try to refine the WholeProgramState.
    // Setting this to zero skips the refinement: return values are treated as
    // Top, and so are field values unless the search below proves them.
    uint64_t max_heap_analysis_iterations{0};
    // The maximum number of rounds of search_field_values(), which runs
    // before the refinement above. Setting this to zero disables it.
    uint64_t field_search_max_rounds{0};
    // How many times a field's value may grow during that search before the
    // field is treated as unknown. Getting a first value does not count.
    uint64_t field_search_widening_delay{2};
    // Bounds the search's incremental reruns: once recursive calls have grown
    // a method's arguments in this many passes over the call graph, the
    // arguments are treated as unknown.
    uint64_t field_search_max_growing_sweeps{20};
    uint32_t big_override_threshold{5};
    UnorderedSet<const DexType*> field_blocklist;
    bool compute_definitely_assigned_ifields{true};
    bool reduce_stringbuilder_concat{false};
    bool merge_adjacent_constant_appends{false};
    bool replace_constant_stringbuilder_tostring_with_const_string{false};

    // With `enable_param_exit_value_summary`, the analysis narrows a call's
    // argument registers by what the callee does with each parameter, which
    // the `areEqual` swap does not allow (see
    // `Transform::Config::swap_kotlin_areequal`). Branch forwarding runs only
    // with the forward_targets option.
    Transform::Config transform = [] {
      Transform::Config config;
      config.swap_kotlin_areequal = false;
      config.forward_targets = false;
      return config;
    }();
    RuntimeAssertTransform::Config runtime_assert;
  };

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NeedsAreEqualRefReservation, Establishes},
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
    };
  }

  std::string get_config_doc() override {
    return trim(R"(
Runs the constant-propagation abstract interpretation over the whole program.

The analysis tracks `Class` values, such as a `Foo.class` literal passed to
another method. Where it proves that a `Class` receiver `c` is `Foo.class`, the
pass can replace `c.isInstance(o)` with an `instance-of` test of `o` against
`Foo`, and `c.cast(o)` with a `check-cast` of `o` to `Foo`.

The method containing the call might not have named `Foo` before, so the pass
replaces the call only where that method is allowed to refer to `Foo`. The store rules
must allow the reference. For example, code in the root store (the primary and
secondary dexes) may not refer to a class in a separately loaded module (a
non-root store). Separately, `InterDexPass` assigns classes to dex files, and
each dex can name only a limited number of distinct types. If
`InterproceduralConstantPropagationPass` runs after `InterDexPass`, it replaces
the call only where the method's dex already names `Foo`, even if that dex could
name more types.

#### Semantic changes in reduce_stringbuilder_concat

The rewrite changes reference identity. `String.concat` returns its receiver
when the argument is empty, where `toString()` allocated a new String, so a
concatenation that could only have produced a new object now produces one of its
operands:
```java
  String a = readName();       // "foo", not a compile-time constant
  String s = a + "";
  s.equals(a);                 // true, before and after
  s == a;                      // before: false. after: true.
```
The old `false` is guaranteed rather than incidental: JLS 15.18.1 specifies the
result of `+` to be a newly created String unless the expression is constant.
Contents never differ; only identity-sensitive code can observe the change --
`==`, `identityHashCode`, `IdentityHashMap`, a monitor held on the result, or a
weak reference to it.

#### Semantic changes in replace_constant_stringbuilder_tostring_with_const_string

This rewrite changes reference identity too, observable through the same
operations. `toString()` allocates a fresh String on every call; the
`const-string` that takes its place resolves to the interned instance of that
text, which is the same object every other occurrence of the literal in the
program resolves to (JLS 3.10.5):
```java
  String s = new StringBuilder().append("foo").toString();
  s.equals("foo");             // true, before and after
  s == "foo";                  // before: false. after: true.
```
    )");
  }

  explicit PassImpl(Config config)
      : Pass("InterproceduralConstantPropagationPass"),
        m_config(std::move(config)) {}

  PassImpl() : PassImpl(Config()) {}

  void bind_config() override {
    bind("replace_moves_with_consts",
         true,
         m_config.transform.replace_moves_with_consts,
         "Replaces a register move with a constant load when the copied "
         "value is known. This can make the old value dead, but a constant "
         "load can take more dex code units than the move it replaces.");
    bind("remove_dead_switch", true, m_config.transform.remove_dead_switch,
         "Removes switch cases that the analysis proves cannot be taken. "
         "It can redirect an unreachable default to the most common "
         "surviving target and replace a switch with one reachable target "
         "by an unconditional jump. Turning this off skips that pruning, "
         "but does not disable conditional-branch pruning.");
    bind("forward_targets",
         false,
         m_config.transform.forward_targets,
         "Forwards branch targets after the other rewrites, as "
         "ConstantPropagationPass does: an edge into a block whose branch "
         "the interprocedural analysis decides on that edge goes straight "
         "to the decided successor. ConstantPropagationPass later forwards "
         "only the branches its own analysis decides.");
    bind("include_virtuals", false, m_config.include_virtuals);
    bind("use_multiple_callee_callgraph",
         false,
         m_config.use_multiple_callee_callgraph,
         "Lets constants flow through calls with multiple possible "
         "targets, subject to `big_override_threshold`. The analysis can "
         "infer a call's result when its possible targets agree on a "
         "constant. This can find more constants, but adds call-graph "
         "work.");
    bind("big_override_threshold", UINT32_C(5), m_config.big_override_threshold,
         "With `use_multiple_callee_callgraph` on, polymorphic calls with "
         "more than this many overrides with code are omitted from the "
         "call graph and their results are treated as unknown by the graph "
         "analysis. Raising the limit can propagate constants through more "
         "calls, at the cost of more analysis work.");
    bind("create_runtime_asserts", false, m_config.create_runtime_asserts,
         "For testing, replaces optimization with checks on selected "
         "parameters, static field reads, and results of static or direct "
         "calls. Provide "
         "`com.facebook.redex.ConstantPropagationAssertHandler` with "
         "`static void paramValueError(int)`, `static void "
         "fieldValueError(String)`, and `static void "
         "returnValueError(String)`.");
    bind("max_heap_analysis_iterations",
         UINT64_C(0),
         m_config.max_heap_analysis_iterations,
         "Maximum number of extra rounds in which the analysis re-analyzes "
         "the whole program using the field values and method return "
         "values found in the previous round, so constants can flow "
         "through field reads and call results; it stops early once a "
         "round learns nothing new. 0 skips these rounds: return values "
         "stay unknown, and so do field values unless "
         "`field_search_max_rounds` proves them. Each round costs build "
         "time.");
    bind("field_search_max_rounds",
         UINT64_C(0),
         m_config.field_search_max_rounds,
         "Maximum number of rounds of the search for instance field values "
         "that runs before the heap analysis iterations; zero disables it.");
    bind("field_search_widening_delay",
         UINT64_C(2),
         m_config.field_search_widening_delay,
         "How many times a field's value may grow during the search for "
         "instance field values before the field is treated as unknown. "
         "Getting a first value does not count.");
    bind("field_search_max_growing_sweeps",
         UINT64_C(20),
         m_config.field_search_max_growing_sweeps,
         "Bounds the incremental reruns of the search for instance field "
         "values: once recursive calls have grown a method's arguments in "
         "this many passes over the call graph, the arguments are treated as "
         "unknown.");
    bind("field_blocklist",
         {},
         m_config.field_blocklist,
         "List of types whose fields that this optimization will omit.");
    bind("compute_definitely_assigned_ifields", true,
         m_config.compute_definitely_assigned_ifields,
         "Whether to predict which instance fields are always written before "
         "they are read, in order to ignore the default value 0.");
    bind("reduce_stringbuilder_concat", false,
         m_config.reduce_stringbuilder_concat,
         "Rewrite two-append String concatenations to String.concat: "
         "`new StringBuilder().append(a).append(b).toString()` becomes "
         "`a.concat(b)`, when both operands are proven non-null, because "
         "`concat` throws on null where `append` writes the text \"null\". The "
         "builder this orphans is only removed by a later "
         "ObjectSensitiveDcePass "
         "run, which is where the saving comes from. Introduces a semantic "
         "change -- see this pass's documentation. Has no effect once InterDex "
         "has run.");
    bind("merge_adjacent_constant_appends", false,
         m_config.merge_adjacent_constant_appends,
         "Merge consecutive `StringBuilder.append(String)` calls whose "
         "operands are all compile-time constants into a single append of the "
         "concatenation, saving one invocation per append removed.");
    bind("replace_constant_stringbuilder_tostring_with_const_string", false,
         m_config.replace_constant_stringbuilder_tostring_with_const_string,
         "Replace a StringBuilder holding one compile-time constant String "
         "with a const-string of the string it would have produced. The "
         "builder this orphans is only removed by a later "
         "ObjectSensitiveDcePass run, which is where the saving comes from. "
         "Introduces a semantic change -- see this pass's documentation.");
  }

  void eval_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  void run_pass(DexStoresVector& stores,
                ConfigFiles& conf,
                PassManager& mgr) override;

  /*
   * run_pass() takes a PassManager object, making it awkward to call in unit
   * tests. run() is a more direct way to call this pass. The caller is
   * responsible for picking the right Config settings.
   */
  void run(const DexStoresVector& stores,
           const ConfigFiles& conf,
           int min_sdk = 0,
           const std::optional<std::string>& = std::nullopt);

  /*
   * Exposed for testing purposes.
   */
  std::unique_ptr<FixpointIterator> analyze(const Scope&,
                                            ImmutableAttributeAnalyzerState*,
                                            ApiLevelAnalyzerState*,
                                            StringAnalyzerState*,
                                            PackageNameState*,
                                            const NullCheckMethods&);

 private:
  [[nodiscard]] bool search_field_values(
      const Scope& scope,
      std::unique_ptr<WholeProgramState> start,
      FixpointIterator* fp_iter);

  void compute_analysis_stats(const WholeProgramState&,
                              const UnorderedSet<const DexField*>&);

  // `x_dex_refs` is set after InterDex; see `can_add_type_ref`.
  void optimize(const Scope&,
                const TypeSystem& type_system,
                const XStoreRefs& xstores,
                const XDexMethodRefs* x_dex_refs,
                const FixpointIterator&,
                const ImmutableAttributeAnalyzerState*,
                const NullCheckMethods& null_check_methods);

  struct Stats {
    // Number of instance fields that are known to be definitely-assigned, i.e.
    // they are being written to before read during their object's construction.
    size_t definitely_assigned_ifields{0};
    // Number of definitely-assigned instance fields for which useful constant
    // values were found; a "useful constant value" is one that is not top, or
    // in case of Booleans 0 or 1, but some other abstract ConstantValue.
    size_t constant_definitely_assigned_ifields{0};
    // Number of fields for which useful constant values were found.
    size_t constant_fields{0};
    // number of methods for which useful constant return values were found.
    size_t constant_methods{0};

    size_t callgraph_nodes{0};
    size_t callgraph_edges{0};
    size_t callgraph_callsites{0};

    size_t heap_analysis_iterations{0};
    size_t field_search_rounds{0};
    size_t field_search_converged{0};
    size_t field_search_widened{0};
    FixpointIterator::Stats fp_iter;
  } m_stats;
  Transform::Stats m_transform_stats;
  // Number of adjacent constant-String appends eliminated by merging.
  size_t m_appends_merged{0};
  // Number of toString() calls replaced by the constant string their
  // single-append builder holds. A builder read by several toString()s counts
  // once per call.
  size_t m_stringbuilder_constant_tostrings_replaced{0};
  // Number of two-append concatenations rewritten to String.concat.
  size_t m_concat_reduced{0};
  // Defaults to true: `run()` never sets it, and treating an unknown pipeline
  // position as post-InterDex keeps ref-adding transformations off.
  bool m_interdex_has_run{true};
  Config m_config;
};

} // namespace interprocedural

} // namespace constant_propagation

using InterproceduralConstantPropagationPass =
    constant_propagation::interprocedural::PassImpl;
