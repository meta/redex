/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DexClass.h"

namespace init_deps {

struct ClinitOrder {
  // Classes of the scope, each after every class of the scope its
  // initialization depends on.
  Scope ordered;
  // The classes of the scope that are not in `ordered`, in scope order: those
  // in an initialization cycle, and those that depend, directly or
  // transitively, on one.
  Scope left_out;
  // The initialization cycles found; a cycle nested in a larger one is not
  // counted again.
  size_t init_cycles{0};
};

/*
 * Foo.<clinit> may read some static fields from class Bar, in which case
 * Bar.<clinit> will be executed first by the VM to determine the values of
 * those fields.
 *
 * Similarly, to ensure that our analysis of Foo.<clinit> knows as much about
 * Bar's static fields as possible, we want to analyze Bar.<clinit> before
 * Foo.<clinit>, since Foo.<clinit> depends on it. As such, we do a topological
 * sort of the classes here based on these dependencies.
 *
 * Note that the class initialization graph is *not* guaranteed to be acyclic.
 * (JLS SE7 12.4.1 indicates that cycles are indeed allowed.) The classes in a
 * cycle, and those that depend on one, are returned in `left_out`.
 * Keeps L22: no initialization order is assumed for them.
 */
[[nodiscard]] ClinitOrder reverse_tsort_by_clinit_deps(const Scope& scope);

/**
 * Similar to reverse_tsort_by_clinit_deps(...), but since we are currently
 * only dealing with instance field from class that only have one <init>
 * so stop when we are at a class that don't have exactly one constructor,
 * we are not dealing with them now so we won't have knowledge about their
 * instance field.
 *
 * The classes are grouped into levels: a class is in a later level than every
 * class whose instance fields its <init> reads, so the classes of one level
 * can be processed in any order once all earlier levels are done. A read that
 * would close a cycle is ignored, and the class it reads from gets a later
 * level.
 */
std::vector<Scope> group_by_init_deps(const Scope& scope,
                                      size_t& possible_cycles);
} // namespace init_deps
