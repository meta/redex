/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest

class SourceBlocksLinesMapping {
  fun total(values: IntArray): Int {
    return sumTwice(values)
  }

  fun totalSameFile(values: IntArray): Int {
    return sumDoubled(values)
  }
}

inline fun sumDoubled(values: IntArray): Int {
  var sum = 0
  for (v in values) {
    sum += 2 * v
  }
  return sum
}
