/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest.objtest

// Companion used by methods that tests mark no_optimizations: the caller's
// main(), the outer class's <clinit>, which constructs the companion, and
// abstract methods that name the companion in their signatures.
class CompanionWithNoOptimizationsUser {
  companion object {
    fun compute(x: Int): Int = x + 1
  }
}

class NoOptimizationsCaller {
  fun main() {
    print(CompanionWithNoOptimizationsUser.compute(1))
  }
}

interface CompanionConsumer {
  fun consume(companion: CompanionWithNoOptimizationsUser.Companion)

  fun consumeAll(companions: Array<CompanionWithNoOptimizationsUser.Companion>)
}
