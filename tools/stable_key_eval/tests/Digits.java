/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest.stablenames;

// Names outside ASCII, written with Java's Unicode escapes so that this file
// stays ASCII. The interface's name, which ends in ARABIC-INDIC DIGIT ONE
// (U+0661), is a legal Java name, but its last character is not the ASCII `1`
// of Kotlin's `Function1`, so `Digits$1` is an anonymous class.
interface Function\u0661 extends Runnable {}

// A class named with DESERET CAPITAL LETTER LONG I (U+10400), a letter outside
// the Basic Multilingual Plane, which a dex spells as two surrogates.
class \uD801\uDC00Host {
  Object callback() {
    return new Runnable() {
      public void run() {}
    };
  }
}

public class Digits {
  public static Object make() {
    return new Function\u0661() {
      public void run() {}
    };
  }
}
