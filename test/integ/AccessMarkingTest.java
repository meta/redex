/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest;

class TestClass {
  int finalizable;
  int not_finalizable;
  static int static_finalizable;
  static int static_not_finalizable;
  static int static_not_finalizable2 = 42;
  static {
    static_finalizable = 42;
  }
  TestClass(TestClass other) {
    static_not_finalizable = 42;
    static_not_finalizable2 = 42;
    finalizable = 23;
    finalizable = 42;
    other.not_finalizable = 23;
    not_finalizable = 42;
  }
}

class NoOptimizationsCaller {
  public void callee() {}

  // The test marks this method no_optimizations, as an app's config does.
  public void marked() {
    callee();
  }
}

class OptimizableCaller {
  public void callee() {}

  public void caller() {
    callee();
  }
}

// The two classes below have the same members. A `-keep,allowobfuscation`
// rule matches every member of the first (see AccessMarkingTest.cpp); no rule
// matches `Unkept`. Only reads access the fields. `called` has a caller in
// another class, so it can be made final but not private; `uncalled` has no
// caller, so it can be made private too.
class KeptAllowObfuscation {
  static int unwritten_static;
  int unwritten;
  public void called() {}
  public void uncalled() {}
}

class Unkept {
  static int unwritten_static;
  int unwritten;
  public void called() {}
  public void uncalled() {}
}

class Caller {
  static int call(KeptAllowObfuscation a, Unkept c) {
    a.called();
    c.called();
    return KeptAllowObfuscation.unwritten_static + a.unwritten +
        Unkept.unwritten_static + c.unwritten;
  }
}
