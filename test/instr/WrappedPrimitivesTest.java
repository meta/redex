/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest;

import org.junit.Test;
import static org.assertj.core.api.Assertions.assertThat;

public class WrappedPrimitivesTest {
  @Test
  public void testTranformableLookup() {
    long[] results = com.facebook.redex.WrappedPrimitives.run();
    assertThat(results.length).isEqualTo(9);
    assertThat(results[0]).isEqualTo(1);
    assertThat(results[1]).isEqualTo(1);
    assertThat(results[2]).isEqualTo(2);
    assertThat(results[3]).isEqualTo(3);
    assertThat(results[4]).isEqualTo(4);
    assertThat(results[5]).isEqualTo(8);
    assertThat(results[6]).isEqualTo(8);
    assertThat(results[7]).isEqualTo(9);
    assertThat(results[8]).isEqualTo(1);
  }

  @Test
  public void testTranformableCastLookup() {
    long[] results = com.facebook.redex.WrappedPrimitives.runWithInterface();
    assertThat(results.length).isEqualTo(2);
    assertThat(results[0]).isEqualTo(1);
    assertThat(results[1]).isEqualTo(1);
  }

  @Test
  public void testUnboxedOperandsOnly() {
    long[] results = com.facebook.redex.WrappedPrimitives.Operands.run();
    assertThat(results.length).isEqualTo(4);
    assertThat(results[0]).isEqualTo(101);
    assertThat(results[1]).isEqualTo(1);
    assertThat(results[2]).isEqualTo(3);
    assertThat(results[3]).isEqualTo(7);
  }

  // Each computation uses the value of the selected wrapper, including when a
  // field load throws. WrappedPrimitivesTestVerify.cpp checks which calls stay
  // wrapped.
  @Test
  public void testLiteralFollowsSelectedWrapper() {
    long[] results = com.facebook.redex.WrappedPrimitives.runLiteralFollowsWrapper();
    assertThat(results.length).isEqualTo(16);
    assertThat(results[0]).isEqualTo(1); // selectLoaded(true)
    assertThat(results[1]).isEqualTo(2); // selectLoaded(false)
    assertThat(results[2]).isEqualTo(1); // swapLoaded(0)
    assertThat(results[3]).isEqualTo(2); // swapLoaded(1)
    assertThat(results[4]).isEqualTo(1); // swapLoaded(2)
    assertThat(results[5]).isEqualTo(2); // sumSelected(true)
    assertThat(results[6]).isEqualTo(4); // sumSelected(false)
    assertThat(results[7]).isEqualTo(2); // caughtLoaded(true)
    assertThat(results[8]).isEqualTo(3); // caughtLoaded(false)
    assertThat(results[9]).isEqualTo(1); // selectParam(L5, true)
    assertThat(results[10]).isEqualTo(0); // selectParam(L5, false) - L5
    assertThat(results[11]).isEqualTo(1); // selectUnknown(true)
    assertThat(results[12]).isEqualTo(0); // selectUnknown(false) - L5
    assertThat(results[13]).isEqualTo(1); // throwingLoad
    assertThat(results[14]).isEqualTo(3); // sharedLoads(true)
    assertThat(results[15]).isEqualTo(6); // sharedLoads(false)
  }
}
