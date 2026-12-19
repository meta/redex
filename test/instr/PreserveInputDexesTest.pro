# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

# ProGuard renames PreserveInputDexesTest and gives three of its methods the
# same short name. Redex's class rename map must recover their original names
# and line ranges from ProGuard's map.

-dontoptimize
-dontshrink
# Some classes that the test app's libraries reference are missing from
# ProGuard's input. The test does not need them: it checks the test class's
# names and method line ranges.
-ignorewarnings
# Keep line numbers, so that the ProGuard map gives the renamed methods line
# ranges.
-keepattributes SourceFile,LineNumberTable

-keep class org.junit.** { *; }
-keep class junit.** { *; }
-keep class sun.misc.** { *; }
-keep class android.test.** { *; }
-keep class android.support.test.** { *; }
-keep class androidx.test.** { *; }

# Keep every other class as it is too: only the test class gets renamed.
-keep class !com.facebook.redex.test.instr.PreserveInputDexesTest { *; }

-keep @com.facebook.redex.test.instr.KeepForRedexTest class *
-keepclassmembers class * {
  @com.facebook.redex.test.instr.KeepForRedexTest *;
}
