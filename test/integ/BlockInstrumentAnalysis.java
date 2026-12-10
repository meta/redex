/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest;

// The members InstrumentPass's basic block tracing looks up and patches in
// its analysis class, with the smallest bodies that keep their shapes.
public class BlockInstrumentAnalysis {
  private static final short[] sMethodStats = new short[0];
  private static short[][] sMethodStatsArray = new short[][] {};
  private static int sNumStaticallyInstrumented = 0;
  private static int sProfileType = 0;
  private static short[] sHitStats = new short[0];
  private static int sNumStaticallyHitsInstrumented = 0;

  public static void onMethodBegin(int offset) {
    ++sMethodStats[offset];
  }

  public static boolean onMethodExit(int offset, short bitvec) {
    sMethodStats[offset + 2] |= bitvec;
    return true;
  }

  public static void onMethodExitUnchecked(int offset, short bitvec) {
    sMethodStats[offset + 2] |= bitvec;
  }

  public static void onBlockHit(int offset) {
    sHitStats[offset] += 1;
  }

  public static void onNonLoopBlockHit(int offset, short bitvec) {
    binaryIncrementer(offset, bitvec);
  }

  private static void binaryIncrementer(int offset, short bitvec) {
    if (bitvec != 0) {
      sHitStats[offset] += 1;
    }
  }
}
