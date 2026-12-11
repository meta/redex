# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

-dontobfuscate
-keep class com.facebook.redex.test.instr.MethodHandleExecTest { *; }
# Looked up by name through MethodHandles.Lookup, or named by the method
# handles of MethodHandleExecIndy.
# Accounts for L11: a lookup by name is reflection.
-keepclassmembers class com.facebook.redex.test.instr.MethodHandleExecTarget {
  public static int add(int, int);
  public static long mix(long, double, int, java.lang.String, java.lang.Object);
  public int virt(int);
  private java.lang.String priv(java.lang.String);
  <init>(int);
  int ifield;
  long lfield;
  java.lang.Object ofield;
  static java.lang.String sfield;
  static int sideEffect(int);
  public static java.lang.String concat(java.lang.String, int);
  public static java.lang.invoke.CallSite bsm(java.lang.invoke.MethodHandles$Lookup, java.lang.String, java.lang.invoke.MethodType, java.lang.invoke.MethodHandle, java.lang.invoke.MethodType, java.lang.String, int);
}
