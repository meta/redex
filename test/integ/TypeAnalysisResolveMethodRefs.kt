/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

class TypeAnalysisResolveMethodRefs {
  fun callOptimizable(f: () -> Int): Int {
    return f()
  }

  fun callNoOptimizations(f: () -> Int): Int {
    return f()
  }

  fun main(): Int {
    return callOptimizable { 1 } + callNoOptimizations { 2 }
  }
}
