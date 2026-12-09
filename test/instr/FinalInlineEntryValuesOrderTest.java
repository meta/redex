/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package redex;

import static org.assertj.core.api.Assertions.*;

import org.junit.Test;

class EntryValuesOrderLog {
  static String log = "";
}

class EntryValuesOrderBase {
  static {
    install();
  }

  static void install() {
    EntryValuesOrderSub.B0 = 7;
    EntryValuesOrderLog.log += "Base";
  }
}

// `B0` keeps its name. In the input, `B0` sorts before `C`, whose encoded
// value is not zero, so when `EntryValuesOrderSub` initializes first, as in
// the test below, ART stores 0 into `B0` after the superclass initializer
// wrote 7 to it. ObfuscatePass names `C` "A00", which sorts before "B0", so in
// the output ART leaves 7 in `B0`.
class EntryValuesOrderSub extends EntryValuesOrderBase {
  static int B0;
  static final int C = 5;
  static int copy;
  static int mirror;

  static {
    copy = B0 + 1;
    mirror = readB0();
  }

  static int readB0() {
    return B0;
  }

  static int getCopy() {
    return copy;
  }

  static int getMirror() {
    return mirror;
  }
}

public class FinalInlineEntryValuesOrderTest {
  // Which value `B0` holds when `EntryValuesOrderSub`'s initializer starts
  // depends on the final order of its fields, which ObfuscatePass changes.
  // Either way, the initializer computes `copy` from the same `B0` that
  // `readB0()` returns. The input yields "Base:0:1"; field renaming can
  // yield "Base:7:8", which no initialization order of the input gives, an
  // older problem that this test does not cover.
  @Test
  public void fieldWrittenBySuperclassInitializerReadConsistently() {
    EntryValuesOrderLog.log = "";
    int copy = EntryValuesOrderSub.getCopy();
    assertThat(EntryValuesOrderLog.log + ":" +
               EntryValuesOrderSub.getMirror() + ":" + copy)
        .isIn("Base:0:1", "Base:7:8");
  }
}
