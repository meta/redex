/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package redex;

import static org.assertj.core.api.Assertions.*;

import org.junit.Test;

class StaticValuesOrderLog {
  static String log = "";
}

class StaticValuesOrderBase {
  static {
    install();
  }

  static void install() {
    StaticValuesOrderSub.A0 = 7;
    StaticValuesOrderLog.log += "Base";
  }
}

// The input encodes no value for `A`: its initializer branches on a class
// constant, so only FinalInlinePassV2 can compute it. `A0` keeps its name,
// and ObfuscatePass renames `A` "A00", which sorts after "A0". Had
// FinalInlinePassV2 encoded `A = 5`, then when `StaticValuesOrderSub`
// initializes first, as in the test below, ART would store 0 into `A0` after
// the superclass initializer wrote 7 to it.
class StaticValuesOrderSub extends StaticValuesOrderBase {
  static int A;
  static int A0;

  static {
    A = StaticValuesOrderLog.class != null ? 5 : 6;
  }

  static int getA0() {
    return A0;
  }

  static int getA() {
    return A;
  }
}

public class FinalInlineStaticValuesOrderTest {
  @Test
  public void fieldWrittenBySuperclassInitializerKeepsItsValue() {
    StaticValuesOrderLog.log = "";
    int a0 = StaticValuesOrderSub.getA0();
    assertThat(StaticValuesOrderLog.log + ":" + a0 + ":" +
               StaticValuesOrderSub.getA())
        .isEqualTo("Base:7:5");
  }
}
