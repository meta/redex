/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest.stablenames;

// This external class models `draw`, an internal Kotlin instance method in
// module `ui_graphics`. Its default argument produces a static `$default`
// helper. The jar lets Redex identify the underlying instance method and
// normalize the helper's module suffix to `$MOD`.
public class Lib {
  public void draw$ui_graphics(int x) {}

  public static void draw$ui_graphics$default(
      Lib lib, int x, int mask, Object marker) {
    lib.draw$ui_graphics(x);
  }
}
