/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redex.test.instr;

import androidx.annotation.RequiresApi;
import java.lang.invoke.CallSite;
import java.lang.invoke.ConstantCallSite;
import java.lang.invoke.MethodHandle;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;

/**
 * Methods and fields that MethodHandleExecTest calls or accesses through method handles, VarHandles
 * and the call sites of MethodHandleExecIndy, and the interface methods with code that dex 037
 * allows.
 */
public class MethodHandleExecTarget {
  static int counter;
  static int bsmCalls;
  static String sfield = "s0";
  int ifield = 7;
  long lfield = 1L << 40;
  volatile Object ofield = "o0";
  final int id;

  MethodHandleExecTarget(int id) {
    this.id = id;
  }

  public static int add(int a, int b) {
    return a + b;
  }

  public static long mix(long a, double b, int c, String d, Object e) {
    return a * 31 + (long) b + c + d.length() + (e == null ? 0 : e.hashCode() % 7);
  }

  public int virt(int x) {
    return id * 100 + x;
  }

  private String priv(String s) {
    return "priv(" + s + "," + id + ")";
  }

  static int sideEffect(int x) {
    counter += x;
    return counter;
  }

  public static String concat(String s, int k) {
    return s.concat("#").concat(String.valueOf(k));
  }

  /**
   * The bootstrap method of the call sites of MethodHandleExecIndy. It checks the type of the
   * target, adds its int argument and the length of its string argument to bsmCalls, and links the
   * call site to the target.
   */
  @RequiresApi(26) // MethodHandle.type, MethodHandle.asType and ConstantCallSite.
  public static CallSite bsm(
      MethodHandles.Lookup lookup,
      String name,
      MethodType type,
      MethodHandle target,
      MethodType expected,
      String tag,
      int k) {
    if (!target.type().equals(expected)) {
      throw new AssertionError(tag);
    }
    bsmCalls += k + tag.length();
    return new ConstantCallSite(target.asType(type));
  }

  interface Greeter {
    default String greet(String name) {
      return "hello " + name + suffix();
    }

    static String suffix() {
      return "!";
    }
  }

  static final class PlainGreeter implements Greeter {}

  static final class LoudGreeter implements Greeter {
    @Override
    public String greet(String name) {
      return Greeter.super.greet(name).toUpperCase();
    }
  }

  static class Sub extends MethodHandleExecTarget {
    Sub(int id) {
      super(id);
    }

    @Override
    public int virt(int x) {
      return -super.virt(x);
    }
  }
}
