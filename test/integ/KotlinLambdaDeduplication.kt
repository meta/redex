/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Two non-capturing lambdas with identical code. kotlinc with -Xlambdas=class
// (the default before Kotlin 2.0) compiles each to its own class with a static
// INSTANCE field, which first() and second() read.
class KotlinLambdaDeduplication {
  fun first(): () -> Any? = { null }

  fun second(): () -> Any? = { null }
}
