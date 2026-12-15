/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redex.test.instr;

public class PreserveInputDexesTest {
  private int mCount;

  public static int answer() {
    return 42;
  }

  public int greet(int times) {
    mCount += times;
    return mCount;
  }

  public String greet(String name) {
    return "hello " + name;
  }
}
