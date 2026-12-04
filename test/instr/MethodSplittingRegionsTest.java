/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest;

import static org.assertj.core.api.Assertions.assertThat;

import org.junit.Test;

/**
 * The region splitter's features, run on a device.
 *
 * <p>Each method has a hot continuation after its cold region that is not the
 * return. Without one the cold region grows to the method exit, whose
 * post-dominator is the CFG's synthetic exit block, and the region is refused
 * (`region_discovery_no_rejoin`). The unit fixtures get the same shape from
 * `nonMergeableRejoin()`.
 */
public class MethodSplittingRegionsTest {

  public static int sink;

  // Feature 1: a cold loop that must move intact.
  public static int relocatedCycle(boolean takeColdPath, int iterations) {
    int total = 1;
    if (takeColdPath) {
      for (int i = 0; i < iterations; i++) {
        total = total * 2 + i;
        total = total * 31 + 0;
        total = total * 31 + 1;
        total = total * 31 + 2;
      }
    }
    total = total ^ 0x5A5A; // the continuation
    return total;
  }

  // Feature 2: values computed cold and read afterwards on the hot path.
  public static int liveOuts(boolean takeColdPath, int seed) {
    int a = 1;
    int b = 2;
    if (takeColdPath) {
      a = seed * 3;
      b = seed + 11;
      a = a * 31 + 0;
      a = a * 31 + 1;
      a = a * 31 + 2;
      a = a * 31 + 3;
      a = a * 31 + 4;
      a = a * 31 + 5;
      a = a * 31 + 6;
      a = a * 31 + 7;
      b = b * 31 + 0;
      b = b * 31 + 1;
      b = b * 31 + 2;
      b = b * 31 + 3;
      b = b * 31 + 4;
      b = b * 31 + 5;
      b = b * 31 + 6;
      b = b * 31 + 7;
    }
    int r = a * 100 + b; // the continuation
    return r;
  }

  // Feature 3: a cold region that throws, whose handler must move with it.
  public static int throwingRegion(boolean takeColdPath, int divisor) {
    int result = 5;
    if (takeColdPath) {
      try {
        result = 100 / divisor;
        result = result * 31 + 0;
        result = result * 31 + 1;
        result = result * 31 + 2;
      } catch (ArithmeticException e) {
        result = 1000 + divisor;
        result = result * 31 + 0;
        result = result * 31 + 1;
        result = result * 31 + 2;
      }
    }
    // The continuation must not be the return block. A block that ends in a
    // return cannot be in a region. That is harmless when the block is the
    // region's post-dominator, and fatal when it is not: growth then tries to
    // take it in (`region_discovery_leaves_before_rejoin`). Ending the
    // continuation with a branch makes it BRANCH_IF instead, and puts the
    // return in its own block.
    result = result ^ 0x5A5A; // the continuation, ends in a branch
    if (result == 0x7F1E2D3C) {
      sink = result;
    }
    return result;
  }

  @Test
  public void testRelocatedCycleRunsCorrectly() {
    assertThat(relocatedCycle(false, 5)).isEqualTo(23131);
    assertThat(relocatedCycle(true, 5)).isEqualTo(-1495985065);
    assertThat(relocatedCycle(true, 0)).isEqualTo(23131);
  }

  @Test
  public void testLiveOutsComeBack() {
    assertThat(liveOuts(false, 4)).isEqualTo(102);
    assertThat(liveOuts(true, 4)).isEqualTo(-104837293);
    assertThat(liveOuts(true, 0)).isEqualTo(-1478082913);
  }

  @Test
  public void testThrowingRegionStillCatches() {
    assertThat(throwingRegion(false, 0)).isEqualTo(23135);
    assertThat(throwingRegion(true, 4)).isEqualTo(722738);
    assertThat(throwingRegion(true, 0)).isEqualTo(29804899);
  }
}
