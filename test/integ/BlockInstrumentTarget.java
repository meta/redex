/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest;

public class BlockInstrumentTarget {
  // The handler is a catch block with a successor: it falls through to the
  // `return`.
  public static int catchFallsThrough(int[] a) {
    int x;
    try {
      x = a[0];
    } catch (ArrayIndexOutOfBoundsException e) {
      x = -1;
    }
    return x + 1;
  }
}
