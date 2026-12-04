/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

/*
 * The dex versions Redex knows, each named after what it adds to the dex
 * format (https://source.android.com/docs/core/runtime/dex-format).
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
