/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest

import androidx.annotation.StringDef
import com.facebook.redex.annotations.SafeStringDef

@SafeStringDef
@StringDef(KtStringDef.ONE, KtStringDef.TWO)
annotation class KtStringDef {
  companion object {
    const val ONE = "one"
    const val TWO = "two"
  }
}
