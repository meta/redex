/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <atomic>
#include <limits>
#include <mutex>
#include <optional>
#include <string>

#include "Debug.h"
#include "KeepReason.h"

namespace ir_meta_io {
class IRMetaIO;
} // namespace ir_meta_io

namespace keep_rules {
namespace impl {
class KeepState;
} // namespace impl
} // namespace keep_rules

using InterdexSubgroupIdx = uint32_t;

enum class RefStateType { ClassState, MethodState, FieldState };

class ReferencedState {
 private:
  struct InnerStruct {
    int8_t m_api_level{-1};

    // 00--invalid; 01 -- class; 10 -- method; 11 -- field.
    uint8_t m_stype : 2;

    // Whether it is referenced from an XML layout.
    bool m_by_resources : 1;

    // ProGuard keep settings
    //
    // Whether any keep rule has matched this. This applies for both `-keep` and
    // `-keepnames`.
    bool m_keep : 1;

    // If m_whyareyoukeeping is true then report debugging information
    // about why this class or member is being kept.
    bool m_whyareyoukeeping : 1;

    // For keep modifiers: -keep,allowshrinking and -keep,allowobfuscation.
    //
    // Instead of m_allowshrinking and m_allowobfuscation, we need to have
    // set/unset pairs for easier parallelization. The unset has a high
    // priority. See the comments in apply_keep_modifiers.
    bool m_set_allowshrinking : 1;
    bool m_unset_allowshrinking : 1;
    bool m_set_allowobfuscation : 1;
    bool m_unset_allowobfuscation : 1;

    // For keep modifier: -keep,includedescriptorclasses
    bool m_includedescriptorclasses : 1;

    bool m_generated : 1;

    // Whether this member is an outlined class or method.
    bool m_outlined : 1;

    bool m_name_used : 1;

    // Class/method policy bits live outside the type-specific union because the
    // method union has no spare bits. Only methods can set these bits; class
    // values are reserved for a possible future use. Applying method flags is a
    // global structural policy, not a per-profile provenance decision. One
    // common bit remains unused.
    bool m_force_hot_in_baseline_profile : 1;
    bool m_force_startup_in_baseline_profile : 1;

    union {
      // This is for class only. Currently, the number of flags is 8. Once new
      // flag is added, please update the corresponding number in comment.
      struct {
        // Whether it is a json serializer/deserializer class for a reachable
        // class.
        bool m_is_serde : 1;

        // Whether this member is referenced by one of the strings in the native
        // libraries. Note that this doesn't allow us to distinguish
        // native -> Java references from Java -> native refs.
        bool m_by_string : 1;

        // Is this member a kotlin class
        bool m_is_kotlin : 1;
        // This may be set on classes, indicating that its static initializer
        // has no side effects.
        bool m_clinit_has_no_side_effects : 1;

        // m_force_rename and m_dont_rename should be set during evaluating
        // RenameClassesPassV2 based on its config file.
        bool m_force_rename : 1;
        bool m_dont_rename : 1;

        // m_renamable_initialized being true means a class' renamable status
        // has been set and can't be changed after that.
        bool m_renamable_initialized : 1;

        // Whether OptimizeEnumsPass created this class to hold the boxed values
        // of enum constants (see EnumUtilsHolders.h).
        bool m_enum_utils_holder : 1;
      };
      // This is for method only. Currently, the number of flags
      // is 8. Once new flag is added, please update the corresponding number in
      // comment.
      struct {
        // assumenosideeffects allows certain methods to be removed.
        bool m_assumenosideeffects : 1;

        bool m_no_optimizations : 1;
        // This is set by the AnalyzePureMethodsPass. It indicates that a method
        // is pure as defined in Purity.h.
        // *WARNING*
        // Any optimisation that might alter the semantics in such a way that it
        // is no longer pure should invalidate this flag. It could also be
        // invalidated by running AnalyzePureMethodsPass which would recompute
        // it.
        bool m_pure_method : 1;

        // This is set by the ImmutableGetters pass. It indicates that a method
        // is pure.
        bool m_immutable_getter : 1;

        // For inlining configurations.
        bool m_dont_inline : 1;
        bool m_force_inline : 1;
        bool m_too_large_for_inlining_into : 1;
        // To prevent outlining code from this method.
        bool m_dont_outline : 1;
      };
      // This is for field only. Currently the number of flags is 1. Once new
      // flag is added, please update the corresponding number in comment.
      struct {
        // Whether a field is used to indicate that an sget cannot be removed
        // because it signals that the class must be initialized at this point.
        bool m_init_class : 1;
      };
    };

    InnerStruct() {
      // Initializers in bit fields are C++20...
      m_stype = 0;

      m_by_resources = false;

      m_keep = false;
      m_whyareyoukeeping = false;

      m_set_allowshrinking = false;
      m_unset_allowshrinking = false;
      m_set_allowobfuscation = false;
      m_unset_allowobfuscation = false;

      m_includedescriptorclasses = false;
      m_generated = false;
      m_outlined = false;
      m_name_used = false;
      m_force_hot_in_baseline_profile = false;
      m_force_startup_in_baseline_profile = false;

      // Only need to initialize the largest field in union.
      m_is_serde = false;
      m_by_string = false;
      m_is_kotlin = false;
      m_clinit_has_no_side_effects = false;
      m_force_rename = false;
      m_dont_rename = false;
      m_renamable_initialized = false;
      m_enum_utils_holder = false;
      m_dont_outline = false;
    }

    void set_state_type(RefStateType stype) {
      switch (stype) {
      case RefStateType::ClassState:
        m_stype = 1;
        break;
      case RefStateType::MethodState:
        m_stype = 2;
        break;
      case RefStateType::FieldState:
        m_stype = 3;
        break;
      default:;
      }
    }

    bool is_class() const { return m_stype == 1; }
    bool is_method() const { return m_stype == 2; }
    bool is_field() const { return m_stype == 3; }

  } inner_struct;

  static_assert(sizeof(InnerStruct) == 4,
                "ReferencedState::InnerStruct layout grew");

  // InterDex subgroup, if any.
  // NOTE: Will be set ONLY for generated classes.
  static constexpr InterdexSubgroupIdx kNoSubgroup =
      std::numeric_limits<InterdexSubgroupIdx>::max();
  InterdexSubgroupIdx m_interdex_subgroup{kNoSubgroup};

  // Going through hoops here to reduce the size of ReferencedState while
  // keeping memory requirements still small in non-default case.
  struct KeepReasons {
    std::mutex m_keep_reasons_mtx;
    keep_reason::ReasonPtrSet m_keep_reasons;
  };
  mutable std::atomic<KeepReasons*> m_keep_reasons{nullptr};

 public:
  explicit ReferencedState(RefStateType stype) {
    inner_struct.set_state_type(stype);
  }

  ReferencedState(const ReferencedState&) = delete;
  ~ReferencedState() { delete m_keep_reasons.load(); }

  ReferencedState& operator=(const ReferencedState& other) {
    if (this != &other) {
      this->inner_struct = other.inner_struct;
      if (other.m_keep_reasons.load() != nullptr) {
        auto& k = ensure_keep_reasons();
        k.m_keep_reasons = other.m_keep_reasons.load()->m_keep_reasons;
      }
    }
    return *this;
  }

  void join_with(const ReferencedState& other) {
    if (this == &other) {
      return;
    }

    // Common flags.
    this->inner_struct.m_by_resources =
        ((this->inner_struct.m_by_resources |
          other.inner_struct.m_by_resources) != 0);
    this->inner_struct.m_keep =
        ((this->inner_struct.m_keep | other.inner_struct.m_keep) != 0);

    this->inner_struct.m_whyareyoukeeping =
        ((this->inner_struct.m_whyareyoukeeping |
          other.inner_struct.m_whyareyoukeeping) != 0);

    this->inner_struct.m_set_allowshrinking =
        ((this->inner_struct.m_set_allowshrinking &
          other.inner_struct.m_set_allowshrinking) != 0);
    this->inner_struct.m_unset_allowshrinking =
        ((this->inner_struct.m_unset_allowshrinking |
          other.inner_struct.m_unset_allowshrinking) != 0);
    this->inner_struct.m_set_allowobfuscation =
        ((this->inner_struct.m_set_allowobfuscation &
          other.inner_struct.m_set_allowobfuscation) != 0);
    this->inner_struct.m_unset_allowobfuscation =
        ((this->inner_struct.m_unset_allowobfuscation |
          other.inner_struct.m_unset_allowobfuscation) != 0);

    this->inner_struct.m_includedescriptorclasses =
        ((this->inner_struct.m_includedescriptorclasses |
          other.inner_struct.m_includedescriptorclasses) != 0);

    // m_generated skipped.

    this->inner_struct.m_outlined =
        ((this->inner_struct.m_outlined & other.inner_struct.m_outlined) != 0);

    // m_name_used skipped.

    this->inner_struct.m_force_hot_in_baseline_profile =
        ((this->inner_struct.m_force_hot_in_baseline_profile |
          other.inner_struct.m_force_hot_in_baseline_profile) != 0);
    this->inner_struct.m_force_startup_in_baseline_profile =
        ((this->inner_struct.m_force_startup_in_baseline_profile |
          other.inner_struct.m_force_startup_in_baseline_profile) != 0);

    if (this->inner_struct.is_class()) {
      this->inner_struct.m_is_serde = ((this->inner_struct.m_is_serde |
                                        other.inner_struct.m_is_serde) != 0);
      this->inner_struct.m_by_string = ((this->inner_struct.m_by_string |
                                         other.inner_struct.m_by_string) != 0);
      this->inner_struct.m_is_kotlin = ((this->inner_struct.m_is_kotlin &
                                         other.inner_struct.m_is_kotlin) != 0);
      this->inner_struct.m_enum_utils_holder =
          ((this->inner_struct.m_enum_utils_holder &
            other.inner_struct.m_enum_utils_holder) != 0);
    } else if (this->inner_struct.is_method()) {
      this->inner_struct.m_assumenosideeffects =
          ((this->inner_struct.m_assumenosideeffects &
            other.inner_struct.m_assumenosideeffects) != 0);
      this->inner_struct.m_no_optimizations =
          ((this->inner_struct.m_no_optimizations |
            other.inner_struct.m_no_optimizations) != 0);
      this->inner_struct.m_pure_method =
          ((this->inner_struct.m_pure_method &
            other.inner_struct.m_pure_method) != 0);
      this->inner_struct.m_immutable_getter =
          ((this->inner_struct.m_immutable_getter &
            other.inner_struct.m_immutable_getter) != 0);
      this->inner_struct.m_dont_inline =
          ((this->inner_struct.m_dont_inline |
            other.inner_struct.m_dont_inline) != 0);
      this->inner_struct.m_force_inline =
          ((this->inner_struct.m_force_inline &
            other.inner_struct.m_force_inline) != 0);
      this->inner_struct.m_too_large_for_inlining_into =
          ((this->inner_struct.m_too_large_for_inlining_into |
            other.inner_struct.m_too_large_for_inlining_into) != 0);
      this->inner_struct.m_dont_outline =
          ((this->inner_struct.m_dont_outline |
            other.inner_struct.m_dont_outline) != 0);
    } else if (this->inner_struct.is_field()) {
      this->inner_struct.m_init_class =
          ((this->inner_struct.m_init_class |
            other.inner_struct.m_init_class) != 0);
    } else {
      always_assert_log(0, "invalid state\n");
    }
  }

  [[nodiscard]] std::string str() const;

  // ProGuard keep options

  // -keep
  // Relies on L07, L08: an entity no rule keeps, or one kept only with
  // allowshrinking, may be deleted.
  [[nodiscard]] bool can_delete() const {
    return (!inner_struct.m_keep || allowshrinking()) &&
           !inner_struct.m_by_resources;
  }

  // -keepnames
  // Relies on L07: what no rule keeps by name may be renamed.
  [[nodiscard]] bool can_rename() const {
    return can_rename_if_also_renaming_xml() && !inner_struct.m_by_resources &&
           !inner_struct.m_name_used;
  }

  // \returns true if the current class' renamable status has been set.
  [[nodiscard]] bool is_renamable_initialized() const {
    return inner_struct.m_renamable_initialized;
  }

  // \returns true if the current class will be renamed in RenameClassesPassV2.
  // Otherwise, returns false.
  [[nodiscard]] bool is_renamable_initialized_and_renamable() const {
    return inner_struct.m_renamable_initialized && inner_struct.m_force_rename;
  }

  /*
   * Returns whether :member can be renamed if references to it from XML
   * resources are also updated accordingly. The optimizing pass in question
   * will be responsible for updating the XML resources.
   */
  [[nodiscard]] bool can_rename_if_also_renaming_xml() const {
    return (!inner_struct.m_name_used && !inner_struct.m_keep) ||
           allowobfuscation();
  }

  [[nodiscard]] bool assumenosideeffects() const {
    always_assert(this->inner_struct.is_method());
    return inner_struct.m_assumenosideeffects;
  }

  [[nodiscard]] bool report_whyareyoukeeping() const {
    return inner_struct.m_whyareyoukeeping;
  }

  // For example, a classname in a layout, e.g. <com.facebook.MyCustomView /> or
  // Class c = Class.forName("com.facebook.FooBar");
  void referenced_by_string() {
    always_assert(this->inner_struct.is_class());
    inner_struct.m_by_string = true;
  }

  [[nodiscard]] bool is_referenced_by_string() const {
    always_assert(this->inner_struct.is_class());
    return inner_struct.m_by_string;
  }

  // A class referenced by resource XML can take the following forms in .xml
  // files under the res/ directory:
  // <com.facebook.FooView />
  // <fragment android:name="com.facebook.BarFragment" />
  //
  // This differs from "by_string" reference since it is possible to rename
  // these string references, and potentially eliminate dead resource .xml files
  void set_referenced_by_resource_xml() {
    inner_struct.m_by_resources = true;
    if (keep_reason::Reason::record_keep_reasons()) {
      add_keep_reason(keep_reason::Reason::make_keep_reason(keep_reason::XML));
    }
  }

  void unset_referenced_by_resource_xml() {
    inner_struct.m_by_resources = false;
    // TODO: Remove the XML-related keep reasons
  }

  [[nodiscard]] bool is_referenced_by_resource_xml() const {
    return inner_struct.m_by_resources;
  }

  void set_is_serde() {
    always_assert(this->inner_struct.is_class());
    inner_struct.m_is_serde = true;
  }

  [[nodiscard]] bool is_serde() const {
    always_assert(this->inner_struct.is_class());
    return inner_struct.m_is_serde;
  }

  void set_root() { set_root(keep_reason::UNKNOWN); }

  /*
   * Mark this DexMember as an entry point that should not be deleted or
   * renamed.
   *
   * The ...args are arguments to the keep_reason::Reason constructor.
   * The typical Redex run does not care to keep the extra diagnostic
   * information of the keep reasons, so it seems worthwhile to forward these
   * arguments to avoid the construction of unused Reason objects when
   * record_keep_reasons() is false.
   *
   * save_keep() saves everything this changes but the keep reasons.
   */
  template <class... Args>
  void set_root(Args&&... args) {
    inner_struct.m_keep = true;
    unset_allowshrinking();
    unset_allowobfuscation();
    if (keep_reason::Reason::record_keep_reasons()) {
      add_keep_reason(
          keep_reason::Reason::make_keep_reason(std::forward<Args>(args)...));
    }
  }

  // Clears the flags that set_root() sets, so the member reads as if no keep
  // rule matched it. To lift a temporary root, use restore_keep() instead.
  void unset_root() {
    inner_struct.m_keep = false;
    inner_struct.m_unset_allowshrinking = false;
    inner_struct.m_unset_allowobfuscation = false;
  }

  void set_root_preserving_renamability() {
    set_root_preserving_renamability(keep_reason::UNKNOWN);
  }

  /*
   * Like set_root(), mark this DexMember as a root, which Redex must not
   * delete. Unlike set_root(), leave whether it may be renamed as it was:
   * can_rename_if_also_renaming_xml(), and so can_rename(), give the same
   * answer before and after. If it may be renamed, it stays renamable, as if
   * a `-keep,allowobfuscation` rule matched it; if it may not, for example
   * because a `-keepnames` rule matches it, it stays so.
   *
   * Use it in a pass's eval_pass for a member that its run_pass needs to
   * still exist, whatever its name is by then. A root member is still deleted
   * when Reachability, the analysis behind RemoveUnreachablePass, does not
   * keep its class, so such a pass roots the class too. Another pass, such as
   * RenameClassesPassV2, may choose in its own eval_pass which classes it
   * renames; a set_root() it sees there stops it from renaming them even
   * after the root is undone.
   *
   * The ...args are as for set_root(). save_keep() saves everything this
   * changes but the keep reasons.
   */
  template <class... Args>
  void set_root_preserving_renamability(Args&&... args) {
    const bool renamable = can_rename_if_also_renaming_xml();
    set_root(std::forward<Args>(args)...);
    if (renamable) {
      // set_root() disallowed obfuscation; allow it again.
      inner_struct.m_unset_allowobfuscation = false;
      set_allowobfuscation();
    }
  }

  /*
   * A pass that roots a member only while it needs it must leave the member's
   * keep state, which decides whether Redex may delete or rename it, exactly
   * as it was before the temporary root. unset_root() does not: it leaves the
   * member as if no keep rule matched it, so a member that `-keepnames`
   * matched becomes renamable. Instead, save the state with save_keep() before
   * set_root() or set_root_preserving_renamability(), and hand it to
   * restore_keep() when done.
   *
   * SavedKeep holds the keep state that those two overwrite: whether any
   * keep rule matched the member, whether a matching rule disallowed
   * shrinking, whether a matching rule disallowed obfuscation, and whether a
   * matching rule allowed obfuscation.
   */
  class SavedKeep {
   private:
    friend class ReferencedState;
    SavedKeep() = default;
    bool m_keep{false};
    bool m_unset_allowshrinking{false};
    bool m_set_allowobfuscation{false};
    bool m_unset_allowobfuscation{false};
  };

  [[nodiscard]] SavedKeep save_keep() const {
    SavedKeep saved;
    saved.m_keep = inner_struct.m_keep;
    saved.m_unset_allowshrinking = inner_struct.m_unset_allowshrinking;
    saved.m_set_allowobfuscation = inner_struct.m_set_allowobfuscation;
    saved.m_unset_allowobfuscation = inner_struct.m_unset_allowobfuscation;
    return saved;
  }

  // Puts back the flags that set_root() or set_root_preserving_renamability()
  // overwrites, as save_keep() saved them. If nothing else changed the
  // member's keep state meanwhile, can_delete(), can_rename() and root() then
  // answer as they did before. A change to these flags since save_keep(), such
  // as a set_root() by another pass, is lost. Recorded keep reasons stay as
  // they are.
  void restore_keep(const SavedKeep& saved) {
    inner_struct.m_keep = saved.m_keep;
    inner_struct.m_unset_allowshrinking = saved.m_unset_allowshrinking;
    inner_struct.m_set_allowobfuscation = saved.m_set_allowobfuscation;
    inner_struct.m_unset_allowobfuscation = saved.m_unset_allowobfuscation;
  }

  [[nodiscard]] const keep_reason::ReasonPtrSet& keep_reasons() const {
    if (!keep_reason::Reason::record_keep_reasons()) {
      // We really should not allow this.
      static keep_reason::ReasonPtrSet SINGLETON;
      return SINGLETON;
    }
    auto& keep_reasons = ensure_keep_reasons();
    return keep_reasons.m_keep_reasons;
  }

  template <class... Args>
  void set_keepnames(Args&&... args) {
    set_has_keep(std::forward<Args>(args)...);
    set_allowshrinking();
    unset_allowobfuscation();
  }

  void set_keepnames() { set_keepnames(keep_reason::UNKNOWN); }

  // This one should only be used by UnmarkProguardKeepPass to unmark proguard
  // keep rule after proguard file processing is finished. Because
  // ProguardMatcher uses parallel processing, using this will result in race
  // condition.
  void force_unset_allowshrinking() {
    inner_struct.m_set_allowshrinking = true;
    inner_struct.m_unset_allowshrinking = false;
  }

  void set_assumenosideeffects() {
    if (this->inner_struct.is_method()) {
      inner_struct.m_assumenosideeffects = true;
    }
  }

  void set_whyareyoukeeping() { inner_struct.m_whyareyoukeeping = true; }

  void set_interdex_subgroup(
      const std::optional<InterdexSubgroupIdx>& interdex_subgroup) {
    m_interdex_subgroup = interdex_subgroup ? *interdex_subgroup : kNoSubgroup;
  }
  [[nodiscard]] InterdexSubgroupIdx get_interdex_subgroup() const {
    return m_interdex_subgroup;
  }
  [[nodiscard]] bool has_interdex_subgroup() const {
    return m_interdex_subgroup != kNoSubgroup;
  }

  // -1 means unknown, e.g. for a method created by Redex
  [[nodiscard]] int8_t get_api_level() const {
    return inner_struct.m_api_level;
  }
  void set_api_level(int32_t api_level) {
    always_assert_log(api_level <= std::numeric_limits<int8_t>::max(),
                      "api level too big");
    inner_struct.m_api_level = static_cast<int8_t>(api_level);
  }

  // no_optimizations: Redex must treat the method's code as unknown and leave
  // it as written. Every pass must keep these rules:
  // - Do not inline anything into it, and do not rewrite its code except in
  //   these ways. Register allocation may rework its registers, adding or
  //   removing register moves. Reference resolution may rewrite a method or
  //   field reference to name the definition it already resolves to, as
  //   ResolveRefsPass::resolve_refs does to establish NoResolvablePureRefs.
  //   That changes how the reference is spelled, not what it refers to. When
  //   an invoke-virtual resolves to an interface method, reference
  //   resolution may also change its opcode to invoke-interface; the call
  //   still refers to the same method. A pass that generates the body of a
  //   placeholder method may write that body. Some static fields hold ids
  //   that Redex may renumber at build time, such as dependency-injection
  //   ids. Redex may replace a read of such a field with the id's final
  //   value, which still selects the same target. Once no code references
  //   the field, the mark does not prevent Redex from removing it, even
  //   while the marked method remains.
  // - Do not copy the method's body into other code or into a new method.
  // - Learn nothing from its body for use elsewhere: not what a call to it
  //   returns, whether it returns or what side effects it has, and not which
  //   values it writes to fields.
  // - While the method exists, keep every class, method and field it still
  //   references after the rewrites above. Names may change, but field
  //   types, parameter and return types, and whether a member is static must
  //   stay the same. Optimizing the code of a method it calls is fine.
  //
  // The code that runs may differ from the code Redex sees: a build step after
  // Redex may patch the body, or a later pass may fill in an empty placeholder.
  // Or the code may depend on where it runs, like caller-sensitive hidden-API
  // and reflection code, or early-startup code.
  //
  // A pass that rewrites, copies or learns from a method body beyond what
  // these rules allow must check `method::is_optimizable` (or this flag)
  // first; a pass that breaks one of these rules has a bug. Set from the
  // `no_optimizations_annotations` and `no_optimizations_blocklist` options
  // (keep_rules::process_no_optimizations_rules), and by some passes on
  // methods whose code they create or rely on.
  //
  // Two of those passes can clear the flag on methods they marked, even if
  // an option marked them too:
  // - ClinitBatchingPass marks its placeholder method, the orchestrator, so
  //   that earlier passes do not discard calls to it just because its body
  //   is empty. It moves the body of each static initializer it batches into
  //   a new method, and fills the orchestrator with calls to those methods.
  //   After batching, ClinitBatchingPass clears the flag, even if it added
  //   no calls. If its analysis reports an unknown target for a call that
  //   may run before the orchestrator, it skips batching and leaves the
  //   flag set.
  // - When enabled, InstrumentPass marks the profiling callbacks named in
  //   `analysis_method_names` on `analysis_class_name`. This keeps other
  //   passes from moving pieces of those callbacks into separate methods.
  //   After adding tracing or hit counting, it looks up the listed names
  //   again and clears the flag on the methods it finds. The shrinker runs
  //   local cleanup optimizations on every method with code, even methods
  //   that still have the flag. InstrumentPass then sets the flag again on
  //   methods matching the listed names. Its `methods_replacement` strategy
  //   skips that cleanup without clearing the flag.
  [[nodiscard]] bool no_optimizations() const {
    always_assert(inner_struct.is_method());
    return inner_struct.m_no_optimizations;
  }
  void set_no_optimizations() {
    always_assert(inner_struct.is_method());
    inner_struct.m_no_optimizations = true;
  }
  void reset_no_optimizations() {
    always_assert(inner_struct.is_method());
    inner_struct.m_no_optimizations = false;
  }

  // Methods and classes marked as "generated" tend to not have stable names,
  // and don't properly participate in coldstart tracking.
  [[nodiscard]] bool is_generated() const { return inner_struct.m_generated; }
  void set_generated() { inner_struct.m_generated = true; }

  [[nodiscard]] bool force_inline() const {
    always_assert(inner_struct.is_method());
    return inner_struct.m_force_inline;
  }
  void set_force_inline() {
    always_assert(inner_struct.is_method());
    inner_struct.m_force_inline = true;
  }
  // dont_inline: no pass may inline the method's body into another method, or
  // use the body to decide what a call to it returns or does. dont_inline alone
  // does not forbid optimizing the method's own code, or an otherwise allowed
  // clone of the whole method as a separate method that keeps this flag.
  // `method::is_optimizable` does not check this flag, so a pass that inlines
  // a callee's body, or uses it to decide what a call returns or does, must
  // check it too; a pass that breaks this rule has a bug.
  //
  // The inliner's `is_inlinable` rejects such a callee. If the callee is also
  // marked force_inline, `is_inlinable` skips this check; that is a gap, not
  // permission to inline. `call_graph::invoke_is_dynamic` returns true for a
  // call that resolves to such a method; constant propagation and type
  // analysis treat that call's result as unknown where they consult
  // `invoke_is_dynamic`.
  // Unless its `dedup_fill_in_stack_trace` option is set, DedupBlocks keeps
  // blocks separate when they contain calls that resolve to such a method. Set
  // from the inliner's `no_inline_annos` and `no_inline_blocklist` options
  // (InlinerConfig::populate), and by passes on methods that must stay separate
  // calls.
  [[nodiscard]] bool dont_inline() const {
    always_assert(inner_struct.is_method());
    return inner_struct.m_dont_inline;
  }
  void set_dont_inline() {
    always_assert(inner_struct.is_method());
    inner_struct.m_dont_inline = true;
  }

  [[nodiscard]] bool force_hot_in_baseline_profile() const {
    always_assert(!inner_struct.is_field());
    return inner_struct.m_force_hot_in_baseline_profile;
  }
  void set_force_hot_in_baseline_profile() {
    always_assert(!inner_struct.is_field());
    inner_struct.m_force_hot_in_baseline_profile = true;
  }
  void reset_force_hot_in_baseline_profile() {
    always_assert(!inner_struct.is_field());
    inner_struct.m_force_hot_in_baseline_profile = false;
  }
  [[nodiscard]] bool force_startup_in_baseline_profile() const {
    always_assert(!inner_struct.is_field());
    return inner_struct.m_force_startup_in_baseline_profile;
  }
  void set_force_startup_in_baseline_profile() {
    always_assert(!inner_struct.is_field());
    inner_struct.m_force_startup_in_baseline_profile = true;
  }
  void reset_force_startup_in_baseline_profile() {
    always_assert(!inner_struct.is_field());
    inner_struct.m_force_startup_in_baseline_profile = false;
  }

  [[nodiscard]] bool immutable_getter() const {
    always_assert(inner_struct.is_method());
    return inner_struct.m_immutable_getter;
  }
  void set_immutable_getter() {
    always_assert(inner_struct.is_method());
    inner_struct.m_immutable_getter = true;
  }

  [[nodiscard]] bool pure_method() const {
    always_assert(inner_struct.is_method());
    return inner_struct.m_pure_method;
  }
  void set_pure_method() {
    always_assert(inner_struct.is_method());
    inner_struct.m_pure_method = true;
  }
  void reset_pure_method() {
    always_assert(inner_struct.is_method());
    inner_struct.m_pure_method = false;
  }

  [[nodiscard]] bool outlined() const { return inner_struct.m_outlined; }
  void set_outlined() { inner_struct.m_outlined = true; }
  void reset_outlined() { inner_struct.m_outlined = false; }
  [[nodiscard]] bool is_cls_kotlin() const {
    always_assert(inner_struct.is_class());
    return inner_struct.m_is_kotlin;
  }
  void set_cls_kotlin() {
    always_assert(inner_struct.is_class());
    inner_struct.m_is_kotlin = true;
  }
  void set_name_used() { inner_struct.m_name_used = true; }
  [[nodiscard]] bool name_used() { return inner_struct.m_name_used; }

  [[nodiscard]] bool init_class() const {
    always_assert(inner_struct.is_field());
    return inner_struct.m_init_class;
  }
  void set_init_class() {
    always_assert(inner_struct.is_field());
    inner_struct.m_init_class = true;
  }
  void set_clinit_has_no_side_effects() {
    always_assert(inner_struct.is_class());
    inner_struct.m_clinit_has_no_side_effects = true;
  }
  [[nodiscard]] bool clinit_has_no_side_effects() const {
    always_assert(inner_struct.is_class());
    return inner_struct.m_clinit_has_no_side_effects;
  }
  void set_enum_utils_holder() {
    always_assert(inner_struct.is_class());
    inner_struct.m_enum_utils_holder = true;
  }
  [[nodiscard]] bool is_enum_utils_holder() const {
    always_assert(inner_struct.is_class());
    return inner_struct.m_enum_utils_holder;
  }

  [[nodiscard]] bool is_force_rename() {
    always_assert(inner_struct.is_class());
    return inner_struct.m_force_rename;
  }

  [[nodiscard]] bool is_dont_rename() {
    always_assert(inner_struct.is_class());
    return inner_struct.m_dont_rename;
  }

  void set_force_rename() {
    always_assert(inner_struct.is_class());
    inner_struct.m_renamable_initialized = true;
    inner_struct.m_force_rename = true;
  }

  void set_dont_rename() {
    always_assert(inner_struct.is_class());
    inner_struct.m_renamable_initialized = true;
    inner_struct.m_dont_rename = true;
  }

  void set_too_large_for_inlining_into() {
    always_assert(inner_struct.is_method());
    inner_struct.m_too_large_for_inlining_into = true;
  }
  void reset_too_large_for_inlining_into() {
    always_assert(inner_struct.is_method());
    inner_struct.m_too_large_for_inlining_into = false;
  }
  [[nodiscard]] bool too_large_for_inlining_into() const {
    always_assert(inner_struct.is_method());
    return inner_struct.m_too_large_for_inlining_into;
  }

  void set_no_outlining() {
    always_assert(inner_struct.is_method());
    inner_struct.m_dont_outline = true;
  }
  void reset_no_outlining() {
    always_assert(inner_struct.is_method());
    inner_struct.m_dont_outline = false;
  }
  [[nodiscard]] bool should_not_outline() const {
    always_assert(inner_struct.is_method());
    return inner_struct.m_dont_outline;
  }

 private:
  // Does any keep rule (whether -keep or -keepnames) match this DexMember?
  [[nodiscard]] bool has_keep() const { return inner_struct.m_keep; }

  /*
   * This should only be called from ProguardMatcher, and is used whenever we
   * encounter a keep rule (regardless of whether it's `-keep` or `-keepnames`).
   */
  template <class... Args>
  void set_has_keep(Args&&... args) {
    inner_struct.m_keep = true;
    if (keep_reason::Reason::record_keep_reasons()) {
      add_keep_reason(
          keep_reason::Reason::make_keep_reason(std::forward<Args>(args)...));
    }
  }

  // There's generally no need to call this; use can_delete() instead.
  [[nodiscard]] bool allowshrinking() const {
    return !inner_struct.m_unset_allowshrinking &&
           inner_struct.m_set_allowshrinking;
  }

  void set_allowshrinking() { inner_struct.m_set_allowshrinking = true; }

  void unset_allowshrinking() { inner_struct.m_unset_allowshrinking = true; }

  // There's generally no need to call this; use can_rename() instead.
  [[nodiscard]] bool allowobfuscation() const {
    return !inner_struct.m_unset_allowobfuscation &&
           inner_struct.m_set_allowobfuscation;
  }

  void set_allowobfuscation() { inner_struct.m_set_allowobfuscation = true; }

  void unset_allowobfuscation() {
    inner_struct.m_unset_allowobfuscation = true;
  }

  [[nodiscard]] bool includedescriptorclasses() const {
    return inner_struct.m_includedescriptorclasses;
  }

  void set_includedescriptorclasses() {
    inner_struct.m_includedescriptorclasses = true;
  }

  KeepReasons& ensure_keep_reasons() const {
    always_assert(keep_reason::Reason::record_keep_reasons());
    // First see whether it's already done to avoid allocating.
    auto* attempt = m_keep_reasons.load();
    if (attempt != nullptr) {
      return *attempt;
    }
    // OK, allocate and CAS.
    auto keep_reasons = std::make_unique<KeepReasons>();
    KeepReasons* expected = nullptr;
    if (m_keep_reasons.compare_exchange_strong(expected, keep_reasons.get())) {
      return *keep_reasons.release();
    }
    return *expected;
  }

  void add_keep_reason(const keep_reason::Reason* reason) {
    always_assert(keep_reason::Reason::record_keep_reasons());
    auto& keep_reasons = ensure_keep_reasons();
    std::lock_guard<std::mutex> lock(keep_reasons.m_keep_reasons_mtx);
    keep_reasons.m_keep_reasons.emplace(reason);
  }

  friend class keep_rules::impl::KeepState;

  // IR serialization class
  friend class ir_meta_io::IRMetaIO;
};
