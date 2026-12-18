/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest

inline fun sumTwice(values: IntArray): Int {
  var sum = 0
  for (v in values) {
    sum += v
  }
  for (v in values) {
    sum += v
  }
  return sum
}
