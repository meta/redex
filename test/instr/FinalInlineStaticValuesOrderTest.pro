# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

-optimizations !class/*, !field/*, !method/*

# Keep @KeepForRedexTest

-keep @com.facebook.redex.test.instr.KeepForRedexTest class *
-keepclassmembers class * {
  @com.facebook.redex.test.instr.KeepForRedexTest *;
}

# Keep classes with @Test or @Before methods

-keepclasseswithmembers class * {
  @org.junit.Test <methods>;
}

-keepclasseswithmembers class * {
  @org.junit.Before <methods>;
}

-keepclassmembers class * {
  <init>(...);
}

# Don't muck with test infra

-keep class org.junit.** { *; }
-keep class junit.** { *; }
-keep class sun.misc.** { *; }
-keep class android.test.** { *; }
-keep class android.support.test.** { *; }
-keep class androidx.test.** { *; }

-optimizations !method/inlining/*

-keepclassmembernames class redex.StaticValuesOrderSub { static int A0; }
