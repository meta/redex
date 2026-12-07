/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package redex;

import static org.assertj.core.api.Assertions.assertThat;

import org.junit.Test;

// Only the second OptimizeEnumsPass run boxes MODE: the first run sees MODE
// reach an Object field in Helpers.remember, and inlining removes that path.
// CHECK-LABEL: class: redex.MODE
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
enum MODE {
  PROFILE,
  CHAT;
}

class Helpers {
  static Object sLast;

  // Every caller passes record == false, so once MethodInlinePass inlined this
  // method and dropped the branch, nothing stores a MODE in an Object field.
  static MODE remember(MODE mode, boolean record) {
    if (record) {
      sLast = mode;
    }
    return mode;
  }

  // Outside the test class, whose kept signatures would keep MODE.
  static MODE pick(boolean chat) {
    return remember(chat ? MODE.CHAT : MODE.PROFILE, false);
  }
}

public class EnumTransformAfterInliningTest {
  @Test
  public void identity() {
    assertThat(Helpers.pick(true) == MODE.CHAT).isTrue();
    assertThat(Helpers.pick(false) == MODE.PROFILE).isTrue();
    assertThat(Helpers.pick(true) == Helpers.pick(false)).isFalse();
  }

  @Test
  public void ordinalAndName() {
    assertThat(Helpers.pick(false).ordinal()).isEqualTo(0);
    assertThat(Helpers.pick(true).ordinal()).isEqualTo(1);
    assertThat(Helpers.pick(true).name()).isEqualTo("CHAT");
  }
}
