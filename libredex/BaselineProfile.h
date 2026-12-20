/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <stdint.h>

#include <string>
#include <vector>

#include "BaselineProfileConfig.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "GlobalConfig.h"
#include "MethodProfiles.h"

struct ConfigFiles;

namespace baseline_profiles {

struct MethodFlags {
  bool hot{false};
  bool startup{false};
  bool post_startup{false};
};

struct BaselineProfile {
  UnorderedMap<const DexMethod*, MethodFlags> methods;
  UnorderedSet<const DexClass*> classes;

  // For output purposes. DO NOT USE DIRECTLY.
  UnorderedSet<std::string> unmatched_classes;
  size_t mark{0};
  // What include_all_startup_classes added: the classes that were not in the
  // profile before, and how many methods.
  UnorderedSet<const DexClass*> startup_classes;
  size_t startup_class_methods{0};

  // Read class lines from the preprocessed profile. Keep unmatched literal
  // lines for output, but count and drop unresolved stable names. Add a
  // resolved class or its recorded merge survivor only if it is still in scope
  // and is not external.
  void load_classes(const Scope& scope,
                    const ConfigFiles& config,
                    const std::string& bp_name);

  void transitively_close_classes(const Scope& scope);
};

// Applies every method's forced H/S bits to this materialized profile,
// inserting entries as needed and preserving other flags. These bits encode a
// single whole-program structural decision and therefore are not conditional
// on the profile's existing membership. Class bits are serialized and merged
// but do not affect profiles. Returns the number of individual H/S bits that
// changed.
size_t apply_forced_method_flags(const Scope& scope, BaselineProfile* profile);

// The huge-method limit the build models dex2oat with,
// `dex2oat.huge_method_max` in the global config.
uint32_t get_huge_method_max(const ConfigFiles& conf);

// How a pass models what dex2oat sees of a method: the huge-method limit, and
// whether the final register allocation has run, which decides how exactly the
// pass can know the size of the method's dex code. Earlier passes may allocate
// registers too, but later ones still change them.
struct Dex2oatModel {
  uint32_t huge_method_max{DEFAULT_ART_HUGE_METHOD_MAX};
  bool registers_allocated{false};
};

// The model for a pass running with `conf`, after the final register
// allocation if `registers_allocated` (`PassManager::regalloc_has_run`).
Dex2oatModel get_dex2oat_model(const ConfigFiles& conf,
                               bool registers_allocated);

// ART's default inline_max_code_units_ (art/compiler/driver/compiler_options.h,
// kDefaultInlineMaxCodeUnits). The optimizing compiler does not inline a
// callee with more code units.
constexpr uint32_t DEFAULT_ART_INLINE_MAX_CODE_UNITS = 32;

// Why dex2oat can never turn a profile entry into compiled code.
//
// Mirrors the gates in the `quick_fn` lambda of `CompileMethodQuick`,
// art/dex2oat/driver/compiler_driver.cc (android17-release), plus the one size
// gate inside the optimizing compiler. All but kHugeMethod are evaluated
// BEFORE the profile is consulted:
//   :455 IsUncompilableMethod -- NOT modelled, see below
//   :459 native    -> dex2oat compiles the method's own JNI stub unless the
//                     boot image has a stub with the same JniStubKey (:474
//                     FindBootJniStub, android15-release and later); the
//                     profile plays no part in either choice, so the entry
//                     buys nothing
//   :482 abstract  -> "Abstract methods don't have code."
//   :484 @NeverCompile
//   :490 <clinit>  -> compiled only under kEverything; app builds use
//                     speed-profile
// and then HGraphBuilder::SkipCompilation
// (art/compiler/optimizing/builder.cc) drops a method larger than
// huge_method_threshold_.
//
// Deliberately NOT modelled: VerificationResults::IsUncompilableMethod, which
// fires when ART's verifier reported VERIFY_ERROR_RUNTIME_THROW or
// VERIFY_ERROR_LOCKING, and class-wide for any class left at
// kRetryVerificationAtRuntime. Reproducing it would mean reproducing ART's
// verifier. It has not been observed to reject any entry of a real profile.
enum class UncompilableReason {
  kNone,
  kNoCode, // abstract or native
  kClinit,
  kNeverCompile,
  kHugeMethod,
};

// Code units in the sense of ART's `InsnsSizeInCodeUnits()`, i.e. what the
// size gates compare against.
//
// Once `dex2oat.registers_allocated`, it is what the backend emits for the
// method's code as it is when asked
// (`instruction_lowering::emitted_code_units`), and it leaves the code
// unchanged. A later pass can still change the code. Every `const-string`
// counts in its 2-unit form: whether a string's index fits 16 bits is decided
// only when the dex is written, and a `const-string/jumbo` takes one unit more
// and can change the layout. So a method near the limit can pass the gates and
// still be too large in the dex, but the gates never drop a method for this.
//
// Before register allocation, it is an estimate: every instruction in the form
// `IRInstruction::size` assumes, plus, with the CFG built, one code unit per
// goto the CFG's layout needs (`cfg.get_size_adjustment()`); without a CFG, it
// adds no layout adjustment to the instructions in the list. With the CFG
// built, this estimate is not a pure query: the block ordering first simplifies
// the CFG (removes unreachable and empty blocks, may shrink the register
// count). So never call it before register allocation for a method another
// thread is reading.
uint32_t dex2oat_code_units(DexMethod* method, const Dex2oatModel& dex2oat);

// The code units UnreachableLoweringPass adds per `unreachable` instruction,
// which it replaces with a call of `createAndThrow` and its move-result.
uint32_t lowered_unreachable_extra_code_units();

// `dex2oat_code_units` for code that UnreachableLoweringPass has not lowered
// yet: what dex2oat sees once every `unreachable` is lowered.
uint32_t dex2oat_code_units_before_unreachable_lowering(DexMethod* method);

UncompilableReason uncompilable_reason(DexMethod* method,
                                       const Dex2oatModel& dex2oat);

// A method's `dex2oat_code_units` and `uncompilable_reason`, for callers that
// need both. Computing the size may simplify the method's CFG, so never compute
// this for a method another thread is reading.
struct Dex2oatFacts {
  uint32_t code_units{0};
  UncompilableReason reason{UncompilableReason::kNone};
};

Dex2oatFacts compute_dex2oat_facts(DexMethod* method,
                                   const Dex2oatModel& dex2oat);

// Whether the profile flags ask dex2oat to compile this entry:
//   IsHotMethod() || (!IsLowMemoryMode() && IsStartupMethod())
// (compiler_driver.cc ShouldCompileBasedOnProfile, android17-release). We model
// the non-low-memory device, which is what these profiles target; on a low-RAM
// device the startup term drops out and the true count is lower.
bool flags_request_compilation(const MethodFlags& flags);

// Whether dex2oat compiles `method` with `baseline_profile`, as modelled by
// `flags_request_compilation` and `uncompilable_reason` above, with their
// caveats: the profile flags request it, and none of the modelled gates keeps
// dex2oat from compiling the method.
//
// The size gate sees the method's code as it is now, so the answer is final
// only once no later pass changes the method. Computing the size may simplify
// the method's CFG, so never ask about a method another thread is reading.
bool dex2oat_compiles(const BaselineProfile& baseline_profile,
                      DexMethod* method,
                      const Dex2oatModel& dex2oat);

// The same for a method whose profile entry has `flags`.
bool dex2oat_compiles(const MethodFlags& flags, const Dex2oatFacts& facts);

struct TopOffSelection {
  // Which methods to add. The SET is deterministic; the order within it is
  // not, so a caller that writes these out has to sort them itself.
  std::vector<DexMethod*> methods;
  // Eligible pool before truncation to the requested count, so a shortfall can
  // be told apart from an exhausted pool.
  size_t candidates{0};
  // How many of `candidates` and of `methods` have a void return TYPE, at any
  // body size -- not only the one-code-unit bodies the padding is drawn from.
  // `methods_returning_void` below `methods.size()` means the ranking ran out
  // of void candidates and fell back to value-returning padding.
  size_t candidates_returning_void{0};
  size_t methods_returning_void{0};
  // Methods the caller's exclusion set kept out of the candidate pool.
  size_t excluded_candidates{0};
};

// Pick up to `count` methods to pad a baseline profile with, smallest first.
//
// Candidates are ranked on, in order: code units, then a void return ahead of
// a value return, then the narrower frame. This is simply a cheap approximation
// for choosing methods that are likely identical (or a few buckets of many
// methods that are identical).
//
// What is left is broken on the deobfuscated name rather than on DexMethod
// order, because this may run after renaming and obfuscated names are
// sequential ids that move whenever unrelated code changes.
//
// `candidate_scope` bounds what may be picked, and the caller must restrict it
// to classes that ship alongside the profile -- for an app bundle, the root
// store. A padding entry naming a module class cannot be resolved when the
// profile is converted to its binary form, so those classes are not considered.
//
// `excluded`, when given, names methods that must never be padded with even
// though they pass every gate above. Redex can decide a method is not worth
// compiling and drop it from a profile without marking it -- padding it back
// in would silently undo that decision.
TopOffSelection select_smallest_topoff_methods(
    const Scope& candidate_scope,
    const BaselineProfile& baseline_profile,
    size_t count,
    const Dex2oatModel& dex2oat,
    const UnorderedSet<const DexMethod*>* excluded = nullptr);

// Returns a tuple of BaselineProfile and UnorderedMap<std::string,
// BaselineProfile> The first is the default profile that will be fed into the
// baseline profile driver as a manual input. The second is a mapping of config
// name to final baseline profile for every baseline profile that redex is
// generating. A generated profile whose config sets include_all_startup_classes
// also holds the classes of `scope` named in `coldstart_classes` up to the
// "ColdStart20PctEnd" marker, and their methods that dex2oat can compile (as
// `dex2oat` models it) as hot. Forced method flags are applied unless
// explicitly deferred.
std::tuple<BaselineProfile, UnorderedMap<std::string, BaselineProfile>>
get_baseline_profiles(
    const Scope& scope,
    const UnorderedMap<std::string, BaselineProfileConfig>& configs,
    const method_profiles::MethodProfiles& method_profiles,
    const std::vector<std::string>& coldstart_classes,
    const Dex2oatModel& dex2oat,
    UnorderedSet<const DexMethodRef*>* method_refs_without_def = nullptr,
    bool apply_forced_flags = true);

// get_baseline_profiles with the build's configs, method profiles and
// cold-start classes.
std::tuple<BaselineProfile, UnorderedMap<std::string, BaselineProfile>>
get_baseline_profiles(
    const Scope& scope,
    ConfigFiles& conf,
    const Dex2oatModel& dex2oat,
    UnorderedSet<const DexMethodRef*>* method_refs_without_def = nullptr,
    bool apply_forced_flags = true);

BaselineProfile get_default_baseline_profile(
    const Scope& scope,
    const UnorderedMap<std::string, BaselineProfileConfig>& configs,
    const method_profiles::MethodProfiles& method_profiles,
    const std::vector<std::string>& coldstart_classes,
    const Dex2oatModel& dex2oat);

BaselineProfile get_default_baseline_profile(const Scope& scope,
                                             ConfigFiles& conf,
                                             const Dex2oatModel& dex2oat);

} // namespace baseline_profiles
