/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redex.test.instr;

import static java.lang.invoke.MethodType.methodType;
import static org.assertj.core.api.Assertions.assertThat;
import static org.junit.Assert.assertThrows;

import androidx.annotation.RequiresApi;
import java.lang.invoke.MethodHandle;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.lang.invoke.VarHandle;
import java.lang.invoke.WrongMethodTypeException;
import org.junit.Test;

/**
 * Runs Redex output of code that d8 compiles to invoke-polymorphic (method handles and VarHandles),
 * invoke-custom, const-method-handle and const-method-type, and of interface methods with code and
 * an invoke-super of one. Each expected value is what the code computes without Redex.
 * MethodHandleExecVerify checks that the methods of Redex's input and output contain these
 * instructions and interface methods.
 */
@RequiresApi(33) // VarHandle and MethodHandles.privateLookupIn; the test runs on API 33.
public class MethodHandleExecTest {
  // The lookup class must not depend on the class that Redex inlines this code into.
  private static MethodHandles.Lookup lookup() throws IllegalAccessException {
    return MethodHandles.privateLookupIn(MethodHandleExecTarget.class, MethodHandles.lookup());
  }

  @Test
  public void methodHandles() throws Throwable {
    MethodHandles.Lookup l = lookup();
    MethodHandle add =
        l.findStatic(
            MethodHandleExecTarget.class, "add", methodType(int.class, int.class, int.class));
    assertThat((int) add.invokeExact(3, 4)).isEqualTo(7);
    assertThat(add.invoke(Integer.valueOf(5), 6)).isEqualTo(11);
    assertThat(add.type().toString()).isEqualTo("(int,int)int");

    MethodHandle mix =
        l.findStatic(
            MethodHandleExecTarget.class,
            "mix",
            methodType(long.class, long.class, double.class, int.class, String.class, Object.class));
    // The handle and its arguments take 8 registers: invoke-polymorphic/range.
    assertThat((long) mix.invokeExact(10L, 2.5, 3, "abcd", (Object) "xyz")).isEqualTo(323L);

    MethodHandle virt =
        l.findVirtual(MethodHandleExecTarget.class, "virt", methodType(int.class, int.class));
    assertThat((int) virt.invokeExact(new MethodHandleExecTarget(2), 5)).isEqualTo(205);
    assertThat((int) virt.invokeExact((MethodHandleExecTarget) new MethodHandleExecTarget.Sub(3), 5))
        .isEqualTo(-305);
    assertThat((int) virt.bindTo(new MethodHandleExecTarget(9)).invokeExact(1)).isEqualTo(901);

    MethodHandle priv =
        l.findSpecial(
            MethodHandleExecTarget.class,
            "priv",
            methodType(String.class, String.class),
            MethodHandleExecTarget.class);
    assertThat((String) priv.invokeExact(new MethodHandleExecTarget(4), "p"))
        .isEqualTo("priv(p,4)");

    MethodHandle ctor =
        l.findConstructor(MethodHandleExecTarget.class, methodType(void.class, int.class));
    assertThat(((MethodHandleExecTarget) ctor.invokeExact(42)).id).isEqualTo(42);

    MethodHandle getter = l.findGetter(MethodHandleExecTarget.class, "ifield", int.class);
    assertThat((int) getter.invokeExact(new MethodHandleExecTarget(0))).isEqualTo(7);
    MethodHandle staticSetter =
        l.findStaticSetter(MethodHandleExecTarget.class, "sfield", String.class);
    MethodHandleExecTarget.sfield = "s0";
    staticSetter.invokeExact("s1");
    assertThat(MethodHandleExecTarget.sfield).isEqualTo("s1");

    MethodHandle inserted = MethodHandles.insertArguments(add, 0, 1000);
    assertThat((int) inserted.invokeExact(1)).isEqualTo(1001);
    MethodHandle filtered =
        MethodHandles.filterReturnValue(
            add,
            l.findStatic(
                MethodHandleExecTarget.class, "sideEffect", methodType(int.class, int.class)));
    MethodHandleExecTarget.counter = 0;
    assertThat((int) filtered.invokeExact(1, 2)).isEqualTo(3);
    assertThat((int) filtered.invokeExact(1, 2)).isEqualTo(6);
    MethodHandle asType = add.asType(methodType(Object.class, Object.class, int.class));
    assertThat(asType.invokeExact((Object) Integer.valueOf(8), 9)).isEqualTo(17);

    // invokeExact requires the call's type to match the handle's type exactly.
    assertThrows(
        WrongMethodTypeException.class,
        () -> {
          int unused = (int) add.invokeExact(1L, 2);
        });

    int sum = 0;
    for (int i = 0; i < 1000; i++) {
      sum = (int) add.invokeExact(sum, i);
    }
    assertThat(sum).isEqualTo(499500);
  }

  @Test
  public void varHandles() throws Throwable {
    MethodHandles.Lookup l = lookup();
    VarHandle ivh = l.findVarHandle(MethodHandleExecTarget.class, "ifield", int.class);
    VarHandle lvh = l.findVarHandle(MethodHandleExecTarget.class, "lfield", long.class);
    VarHandle ovh = l.findVarHandle(MethodHandleExecTarget.class, "ofield", Object.class);
    VarHandle svh = l.findStaticVarHandle(MethodHandleExecTarget.class, "sfield", String.class);
    VarHandle avh = MethodHandles.arrayElementVarHandle(int[].class);

    MethodHandleExecTarget m = new MethodHandleExecTarget(1);
    assertThat((int) ivh.get(m)).isEqualTo(7);
    ivh.set(m, 11);
    assertThat(m.ifield).isEqualTo(11);
    assertThat((boolean) ivh.compareAndSet(m, 11, 12)).isTrue();
    assertThat((boolean) ivh.compareAndSet(m, 11, 13)).isFalse();
    assertThat((int) ivh.getAndAdd(m, 5)).isEqualTo(12);
    assertThat(m.ifield).isEqualTo(17);

    assertThat((long) lvh.getAndSet(m, 5L)).isEqualTo(1L << 40);
    assertThat((long) lvh.getVolatile(m)).isEqualTo(5L);

    assertThat(ovh.compareAndExchange(m, (Object) "o0", (Object) "o1")).isEqualTo("o0");
    assertThat(m.ofield).isEqualTo("o1");

    svh.setRelease("s2");
    assertThat((String) svh.getAcquire()).isEqualTo("s2");

    int[] arr = new int[] {1, 2, 3};
    avh.setVolatile(arr, 1, 20);
    assertThat((int) avh.getAndAdd(arr, 2, 30)).isEqualTo(3);
    assertThat(arr).containsExactly(1, 20, 33);
  }

  @Test
  public void customCallSites() {
    assertThat(MethodHandleExecTarget.bsmCalls).isEqualTo(0);
    assertThat(MethodHandleExecIndy.callAdd(20, 22)).isEqualTo(42);
    assertThat(MethodHandleExecIndy.callConcat("a", 7)).isEqualTo("a#7");
    // The bootstrap method adds its int argument plus the length of its string argument.
    assertThat(MethodHandleExecTarget.bsmCalls).isEqualTo((1 + 3) + (100 + 6));
    // A call site is linked once, however often it runs.
    assertThat(MethodHandleExecIndy.callAdd(1, 1)).isEqualTo(2);
    assertThat(MethodHandleExecTarget.bsmCalls).isEqualTo((1 + 3) + (100 + 6));
    // An identical call site in another method is linked separately.
    assertThat(MethodHandleExecIndy.callAdd2(2, 3)).isEqualTo(5);
    assertThat(MethodHandleExecTarget.bsmCalls).isEqualTo((1 + 3) + (100 + 6) + (1 + 3));
  }

  @Test
  public void interfaceMethods() {
    assertThat(new MethodHandleExecTarget.PlainGreeter().greet("art")).isEqualTo("hello art!");
    assertThat(new MethodHandleExecTarget.LoudGreeter().greet("art")).isEqualTo("HELLO ART!");
  }

  @Test
  public void constantMethodHandlesAndTypes() {
    assertThat(MethodHandleExecIndy.constHandle()).isEqualTo(42);
    assertThat(MethodHandleExecIndy.constVirtualHandle(new MethodHandleExecTarget(5)))
        .isEqualTo(503);
    MethodType type = (MethodType) MethodHandleExecIndy.constType();
    assertThat(type).isEqualTo(methodType(int[].class, String.class, long.class));
    // Different constants loaded in one method are different objects.
    assertThat(MethodHandleExecIndy.constantsAreDistinct()).isTrue();
  }
}
