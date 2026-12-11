/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <mutex>
#include <optional>
#include <string>
#include <vector>

#include "ClassHierarchy.h"
#include "ConcurrentContainers.h"
#include "DexMemberRefs.h"
#include "Pass.h"
#include "Shrinker.h"

// Relies on L14: cold code runs one frame deeper.
class HotColdMethodSpecializingPass : public Pass {
 public:
  struct Stats {
    size_t methods_with_efficient_cold_frontier{0};
    size_t methods_with_inefficient_cold_frontier{0};
    size_t unspecializable_cold_code{0};
    size_t methods_with_unknown_supertypes{0};
    size_t proposed_cold_frontier_blocks{0};
    size_t pruned_cold_frontier_blocks{0};
    size_t selected_cold_frontier_blocks{0};
    uint64_t original_code_units{0};
    uint64_t hot_code_units{0};
    uint64_t cold_code_units{0};
    bool empty() const {
      return methods_with_efficient_cold_frontier +
                     methods_with_inefficient_cold_frontier ==
                 0 &&
             unspecializable_cold_code == 0 &&
             methods_with_unknown_supertypes == 0 &&
             proposed_cold_frontier_blocks + pruned_cold_frontier_blocks +
                     selected_cold_frontier_blocks ==
                 0 &&
             original_code_units == 0;
    }
    Stats& operator+=(const Stats& other) {
      methods_with_efficient_cold_frontier +=
          other.methods_with_efficient_cold_frontier;
      methods_with_inefficient_cold_frontier +=
          other.methods_with_inefficient_cold_frontier;
      unspecializable_cold_code += other.unspecializable_cold_code;
      methods_with_unknown_supertypes += other.methods_with_unknown_supertypes;
      proposed_cold_frontier_blocks += other.proposed_cold_frontier_blocks;
      pruned_cold_frontier_blocks += other.pruned_cold_frontier_blocks;
      selected_cold_frontier_blocks += other.selected_cold_frontier_blocks;
      original_code_units += other.original_code_units;
      hot_code_units += other.hot_code_units;
      cold_code_units += other.cold_code_units;
      return *this;
    }
  };

  struct Config {
    float threshold_factor{1.667};
    float threshold_offset{16};
    std::vector<std::string> blocklist;
  };

  HotColdMethodSpecializingPass() : Pass("HotColdMethodSpecializingPass") {}

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NeedsAreEqualRefReservation, Establishes},
        {HasSourceBlocks, RequiresAndEstablishes},
        {NoResolvablePureRefs, Preserves},
        {SpuriousGetClassCallsInterned, Preserves},
        {InitialRenameClass, Preserves},
        {UltralightCodePatterns, Preserves},
    };
  }

  std::string get_config_doc() override {
    return trim(R"(
This optimization pass identifies methods with a significant pure hot prefix
followed by cold code. It then splits these methods into two separate methods:
a hot method and a cold method.
The resulting hot method includes calls to the newly created cold method,
replacing the original conditional transitions from hot to cold blocks.
The split-out code retains the hot prefix, which will be executed twice at
runtime. To optimize further, any unreachable code in the cold method is
replaced with an "unreachable" instruction, reducing the code size regression.
The now smaller hot method may be inlined into any callers.
This pass is inspired by partial inlining, which also has a notion of a pure
hot prefix, which also makes it different from the MethodSplittingPass, which
will never duplicate leading basic blocks.
    )");
  }

  void bind_config() override;

  void run_pass(DexStoresVector& stores,
                ConfigFiles& config,
                PassManager& mgr) override;

  // Names the cold copies of one run of the pass. The analyses may use it
  // concurrently.
  //
  // The name-deciding types of a class are the class, its subtypes (its
  // subclasses or, for an interface, its subinterfaces and every class
  // implementing it), and every superclass and superinterface of any of
  // these. A name is taken for a cold copy in the class when, as it was before
  // this run, a method reference of that name and prototype names one of
  // them, or one of them declares a method of that name and parameter types,
  // whatever its return type; see `is_taken` in the .cpp file.
  //
  // `scope` must contain every analyzed method's declaring class and all of
  // its subtypes that are classes of the app. External subtypes need not be
  // in it: the constructor walks every external class. Relies on L10: a type
  // missing from the input is not a subtype of a class of the app. While the
  // analyses use it, no class's methods or supertypes may change, and only
  // `Naming` may create method references with the names it tries; `run_pass`
  // adds the cold copies to their classes only after all analyses.
  class Naming {
   public:
    // Finds, in one parallel walk of `scope` and of the external classes, the
    // classes with a name-deciding type missing from the input. Keeps a
    // reference to `scope`, which it reads again when a name check first needs
    // the subtype maps.
    explicit Naming(const Scope& scope);
    Naming(Scope&&) = delete;

    // Makes the reference for a proposed cold copy of `method` in pass run
    // `iteration`, under the first free name of
    // `<name>$hcms$<iteration>`, `<name>$hcms$<iteration>r$0`, ... where
    // `<name>` is `method`'s name. The reference is in `method`'s class and
    // has its prototype. Returns nullptr, and makes nothing, when a
    // name-deciding type of that class is missing from the input: its methods
    // are unknown, so no name can be shown to be free. Call it at most once
    // per method.
    DexMethodRef* make_cold_copy_ref(const DexMethod* method, size_t iteration);

   private:
    bool is_taken(const DexClass* cls, const DexString* name, DexProto* proto);

    const std::vector<const DexType*>& get_name_deciding_types(
        const DexClass* cls);

    const Scope& m_scope;
    // The classes in `m_scope` and the external classes, and their
    // superclasses and superinterfaces, that have a name-deciding type missing
    // from the input.
    InsertOnlyConcurrentSet<const DexType*>
        m_types_with_missing_name_deciding_types;
    // The subclasses, implementors and subinterfaces of each type, built
    // from `m_scope` when a name check first needs them.
    std::once_flag m_subtypes_once;
    std::optional<SubtypeMaps> m_subtypes;
    // Each class to its name-deciding types. An entry is computed when a name
    // check in the class first needs it; checks that need it at the same time
    // may each compute it, and get equal values.
    InsertOnlyConcurrentMap<const DexClass*, std::vector<const DexType*>>
        m_name_deciding_types;
    // The names that this run made `DexString`s for: no `DexString` held them
    // when a name check first saw them.
    InsertOnlyConcurrentSet<std::string> m_made_names;
    // The cold copy references that this run has made. A name check leaves
    // them out, so a name depends only on what existed before the run.
    InsertOnlyConcurrentSet<DexMethodSpec> m_made_refs;
  };

  static Stats analyze_and_specialize(const Config& config,
                                      size_t iteration,
                                      Naming& naming,
                                      DexMethod* method,
                                      DexMethod** cold_copy,
                                      shrinker::Shrinker* shrinker = nullptr);

 private:
  size_t m_iteration{0};
  Config m_config;
};
