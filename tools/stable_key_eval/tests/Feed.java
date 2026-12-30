/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest.stablenames;

// javac numbers the anonymous classes `Feed$1` and `Feed$2`; `Plain` has
// no compiler ordinal.
public class Feed {
  public Runnable first() {
    return new Runnable() {
      @Override
      public void run() {
        System.out.println("first");
      }
    };
  }

  public Runnable second() {
    return new Runnable() {
      @Override
      public void run() {
        System.out.println("second");
        System.out.println("second");
      }
    };
  }
}

class Plain {
  int value;
}
