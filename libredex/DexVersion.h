/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

/*
 * The dex versions Redex knows, and how Redex uses a dex version.
 *
 * A dex file's version (the "dex\n0NN" magic) names its file format: the
 * instructions, sections and class shapes the file may contain, as the dex
 * format and Dalvik bytecode specs define them
 * (https://source.android.com/docs/core/runtime/dex-format). The API level
 * (RedexOptions::min_sdk) is a separate axis: the Android releases the app
 * must run on, and so the runtime and framework behavior it can rely on.
 * Never infer one from the other.
 *
 * 1. The version names the file format, not code meaning: an instruction
 *    means the same in every version that allows it. Passes and analyses
 *    use the version to decide whether a form is legal, never how to
 *    interpret it. They handle every instruction they can meet, which
 *    PassManager limits to the versions they declare (see 2), except in
 *    eval_pass (see the known gaps). What a pass that declares dex 038 or
 *    039 does with call sites and method handles: DexMethodHandle.h and
 *    DexCallSite.h.
 *
 * 2. Redex checks the version in four places, and each check draws the
 *    line where the dex format spec draws it, not where an ART version
 *    happens to, except where the known gaps below say otherwise:
 *    - input acceptance: DexLoader accepts only a known version no newer
 *      than the `support_dex_version` option, and ToolsCommon requires all
 *      input dex files to have the same version;
 *    - pass readiness: before a pass runs, PassManager aborts if the input
 *      is newer than Pass::pass_support_dex_version() and its feature scan
 *      found a feature that the input's version has and the pass's lacks;
 *    - format legality: for dex 037 and later input, PassManager requires
 *      ClassReorderingPass, which puts each class after its superclass and
 *      interfaces in the same dex file, an order the dex format requires
 *      in every version and ART enforces from dex 037;
 *    - invoke-super targets: while `validate_invoke_super` is on, for input
 *      older than dex 037 IRTypeChecker rejects an invoke-super that names
 *      an interface the app defines with only app interfaces above it:
 *      constraint A24 forbids naming an interface before dex 037, and no
 *      app interface then has a default method for the call to run.
 *    Redex writes the input's version into every output dex file. So no
 *    pass may add a feature that version forbids: a transformation that
 *    would need one must not happen, and a pass reads the version only to
 *    avoid such transformations. For example, before dex 037 class merging
 *    splits a group whose merged dispatch would call an interface default
 *    method with an invoke-super.
 *
 * Known gaps:
 * - Input can already contain a form its version forbids: d8 compiles a
 *   call to a library interface's default method, such as Kotlin's
 *   `super.onBindingDied(name)` in a ServiceConnection, to an invoke-super
 *   that names the interface even in a dex 035 file, which constraint A24
 *   allows only from dex 037. Android versions whose library has that
 *   method run it. Redex accepts such input, and likewise a call that
 *   names an app interface extending such a library interface.
 * - Nothing checks that every feature of the output fits the version
 *   Redex writes.
 * - PassManager checks a pass's version only before its run_pass. Every
 *   pass's eval_pass runs earlier, before any check.
 * - PassManager scans for features once, at the first pass that needs the
 *   scan, and reuses the result, so it does not see a feature that a later
 *   pass adds. The scan also misses a dex 037 feature: an invoke-super
 *   that names a method of an interface Redex has no class for. It counts
 *   an invoke-direct that names a method of an interface Redex has a
 *   class for as a dex 037 feature, though constraint A24 forbids such an
 *   invoke-direct in every version.
 * - RedexOptions::input_dex_version defaults to dex 035, so a PassManager
 *   run whose caller never sets it, as in many unit tests, treats its
 *   code as dex 035.
 * - ClinitOutlinePass, ClinitBatchingPass and MethodSplittingPass (with
 *   `split_clinits`, its default) can move code out of an interface's
 *   <clinit> into a new static method of that interface and call it with
 *   an invoke-static, without checking the version.
 * - The dex format requires that class order in every version, but
 *   PassManager requires ClassReorderingPass only for dex 037 and later
 *   input, where ART enforces it; for older input DexOutput only counts
 *   order violations unless `enforce_class_order` is set.
 */
namespace dex_version {

// Dex 035: the baseline format, which most Android releases before 7.0 use.
inline constexpr int kBaseline = 35;

// Dex 037 (Android 7.0): default methods. Interfaces may define default
// methods and static methods besides <clinit>, and an invoke-super or
// invoke-static may name an interface method (constraint A24).
inline constexpr int kDefaultMethods = 37;

// Dex 038 (Android 8.0): method handles. invoke-polymorphic, invoke-custom,
// the call site and method handle sections, and method handle and method
// type values in call sites, static field values and annotations.
inline constexpr int kMethodHandles = 38;

// Dex 039 (Android 9): const-method-handle and const-method-type.
inline constexpr int kConstMethodHandles = 39;

// The newest version Redex reads. A pass names the newest version whose
// features it supports instead of using kNewest, so that adding a newer
// version here does not raise what the pass claims to support.
inline constexpr int kNewest = kConstMethodHandles;

} // namespace dex_version
