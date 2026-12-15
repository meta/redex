/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest;

class Base {
  public void m() {}
}

class Sub extends Base {
  @Override
  public void m() {}
}

// The test lists this class in the no_optimizations blocklist.
class Blocked {
  static void use(Sub s) {
    s.m();
  }
}

class Optimized {
  static void use(Sub s) {
    s.m();
  }
}
