/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest.stablenames;

// `UsesLib$1` calls the library helper `Lib.draw$ui_graphics$default`; the
// app's dex does not hold `Lib`, a library jar does.
public class UsesLib {
  public static Runnable make(final Lib lib) {
    return new Runnable() {
      @Override
      public void run() {
        Lib.draw$ui_graphics$default(lib, 1, 0, null);
      }
    };
  }
}
