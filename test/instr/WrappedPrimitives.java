/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redex;

import java.util.Arrays;

class Constants {
  public static final long ONE = 1L;
  public static final long TWO = 2L;
  public static final long THREE = 3L;
  public static final long FOUR = 4L;
  public static final long FIVE = 5L;
  public static final long SIX = 6L;
  public static final long SEVEN = 7L;
  public static final long EIGHT = 8L;
  public static final long NINE = 9L;
}

class MyLong {
  final long value;
  public MyLong(long value) {
    this.value = value;
  }

  public long plus(MyLong other) {
    return value + other.value;
  }

  public long plus(long other) {
    return value + other;
  }

  public static MyLong make(long value) {
    return new MyLong(value);
  }
};

class Bad {
  static void escape(MyLong l) {}
}

class AllValues {
  public static final MyLong L1 = MyLong.make(Constants.ONE);
  public static final MyLong L2 = new MyLong(Constants.TWO);
  public static final MyLong L3 = new MyLong(Constants.THREE);
  public static final MyLong L4 = new MyLong(Constants.FOUR);
  public static final MyLong L5 = new MyLong(System.currentTimeMillis());
  public static final MyLong L6 = new MyLong(System.currentTimeMillis() > 100 ? 101L : 100L);
  public static final MyLong L7;
  public static final MyLong L8 = new MyLong(Constants.EIGHT);

  static {
    MyLong defaultLong = new MyLong(666L);
    Bad.escape(L2);
    L7 = System.currentTimeMillis() > 100 ? new MyLong(Constants.SEVEN) : defaultLong;
  }
}

// Its static initializer throws on device, so loading `L10` throws, but
// constant propagation knows the wrapper the field holds when the initializer
// completes.
class Failing {
  public static final MyLong L10 = new MyLong(10L);

  static {
    if (System.currentTimeMillis() > 100) {
      throw new IllegalStateException();
    }
  }
}

class Intermediate {
  public static final MyLong L8 = AllValues.L8;
}

class Intermediate2 {
  public static final MyLong L8 = Intermediate.L8;
}

class MoreValues {
  public static final MyLong L9;

  static {
    // This oddball case is important to guard against a field that is
    // uncontroversially understood as wrapping a known constant, but comes in
    // an atypical form with two sput-object instructions on the field.
    if (System.currentTimeMillis() > 100) {
      System.out.println("x");
      L9 = new MyLong(Constants.NINE);
    } else {
      System.out.println("y");
      L9 = new MyLong(9);
      Bad.escape(L9);
    }
  }
}

interface Unsafe {
  long getLong(long l);
  long peekLong(long l);
}

interface Safe {
  long getLong(MyLong l);
  long peekLong(MyLong l);
}

interface ThingToUse extends Safe {

}

class Receiver implements ThingToUse, Safe, Unsafe {
  public long getLong(MyLong l) {
    return l.value;
  }

  public long getLong(long l) {
    return l;
  }

  public long peekLong(MyLong l) {
    return l.value;
  }

  public long peekLong(long l) {
    return l;
  }

  public long describe(Object o, MyLong l) {
    return (o instanceof MyLong ? 100 : 0) + l.value;
  }

  public long describe(Object o, long l) {
    return (o instanceof MyLong ? 100 : 0) + l;
  }

  public long sum(MyLong a, MyLong b) {
    return a.value + b.value;
  }

  public long sum(long a, long b) {
    return a + b;
  }

  public static class Logger {
    static void markFetched(MyLong l) {
    }
  }
}

public class WrappedPrimitives {

  private static final Object LOCK = new Object();

  // Larger method for actually running in instr test and asserting via JUnit
  public static long[] run() {
    long[] results = new long[9];
    Receiver r = new Receiver();
    results[0] = r.getLong(AllValues.L1);
    results[1] = r.peekLong(AllValues.L1);
    results[2] = r.getLong(AllValues.L2);
    MyLong local3 = AllValues.L3;
    results[3] = r.getLong(local3);
    Receiver.Logger.markFetched(local3);
    results[4] = r.getLong(AllValues.L4);
    results[5] = r.getLong(Intermediate.L8);
    results[6] = r.getLong(Intermediate2.L8);
    results[7] = r.getLong(MoreValues.L9);
    results[8] = r.getLong(System.currentTimeMillis() > 100 ? AllValues.L1 : AllValues.L2);
    return results;
  }

  // Smaller methods that are suitable for verifying via s-expr comparisons.
  public static long simple(Receiver r) {
    return r.getLong(AllValues.L1);
  }

  public static long simpleCast(ThingToUse t) {
    return t.getLong(AllValues.L1);
  }

  public static long multipleDefs(Receiver r) {
    return r.getLong(System.currentTimeMillis() > 100 ? AllValues.L1 : AllValues.L2);
  }

  // Both wrappers are loaded before the branch that selects one of them. A
  // register copy may supply the selected wrapper, so the call stays wrapped.
  public static long selectLoaded(Receiver r, boolean flag) {
    MyLong a = AllValues.L1;
    MyLong b = AllValues.L2;
    MyLong x = flag ? a : b;
    return r.getLong(x);
  }

  // The wrappers trade places on every iteration, so the one that reaches the
  // call depends on the number of iterations; register copies swap them, so
  // the call stays wrapped.
  public static long swapLoaded(Receiver r, int swaps) {
    MyLong x = AllValues.L1;
    MyLong y = AllValues.L2;
    for (int i = 0; i < swaps; i++) {
      MyLong t = x;
      x = y;
      y = t;
    }
    return r.getLong(x);
  }

  // Both arguments get the same selected wrapper. A register copy may supply
  // it, so the call stays wrapped.
  public static long sumSelected(Receiver r, boolean flag) {
    MyLong a = AllValues.L1;
    MyLong b = AllValues.L2;
    MyLong x = flag ? a : b;
    return r.sum(x, x);
  }

  // The wrapper that reaches the call depends on whether the try block throws;
  // on the path from the handler, a register copy carries it to the call, so
  // the call stays wrapped.
  public static long caughtLoaded(Receiver r, boolean fail) {
    MyLong x = AllValues.L1;
    try {
      x = AllValues.L2;
      if (fail) {
        throw new RuntimeException();
      }
      x = AllValues.L3;
    } catch (RuntimeException e) {
    }
    return r.getLong(x);
  }

  // A parameter may reach the call: the call stays wrapped.
  public static long selectParam(Receiver r, MyLong p, boolean flag) {
    MyLong a = AllValues.L1;
    MyLong x = flag ? a : p;
    return r.getLong(x);
  }

  // A wrapper whose value is unknown may reach the call: the call stays
  // wrapped.
  public static long selectUnknown(Receiver r, boolean flag) {
    MyLong a = AllValues.L1;
    MyLong b = AllValues.L5;
    MyLong x = flag ? a : b;
    return r.getLong(x);
  }

  // Before unboxing, both calls read the wrapper register that each branch
  // loads straight into. Each of the three arguments gets its own copy of the
  // constant.
  public static long sharedLoads(Receiver r, boolean flag) {
    MyLong x = flag ? AllValues.L1 : AllValues.L2;
    return r.sum(x, x) + r.getLong(x);
  }

  // Loading `Failing.L10` throws, so `getLong` must still receive 1. After
  // unboxing, `LocalDce` in `InstrumentPass` may replace the unused field load
  // with `init-class`. `InitClassLoweringPass` turns it into a static field
  // read so that `Failing`'s static initializer still runs and throws.
  public static long throwingLoad(Receiver r) {
    MyLong x = AllValues.L1;
    try {
      x = Failing.L10;
    } catch (LinkageError e) {
    }
    return r.getLong(x);
  }

  public static long[] runLiteralFollowsWrapper() {
    Receiver r = new Receiver();
    return new long[] {
      selectLoaded(r, true),
      selectLoaded(r, false),
      swapLoaded(r, 0),
      swapLoaded(r, 1),
      swapLoaded(r, 2),
      sumSelected(r, true),
      sumSelected(r, false),
      caughtLoaded(r, true),
      caughtLoaded(r, false),
      selectParam(r, AllValues.L5, true),
      selectParam(r, AllValues.L5, false) - AllValues.L5.value,
      selectUnknown(r, true),
      selectUnknown(r, false) - AllValues.L5.value,
      throwingLoad(r),
      sharedLoads(r, true),
      sharedLoads(r, false),
    };
  }

  // Another expected usage; Interface type is given, and will need a check-cast
  // to underlying impl which has the unwrapped method. Will need to ensure that
  // monitor-enter/exit instructions are properly balanced under such an
  // insertion
  public static synchronized long[] runMonitor(ThingToUse t) {
    long[] results = new long[1];
    long l;
    synchronized (LOCK) {
      l = t.getLong(AllValues.L1);
    }
    results[0] = l;
    return results;
  }

    public static synchronized long[] runAnother(ThingToUse t) {
    String tag = "X";
    long[] results = new long[1];
    try {
      results[0] = t.getLong(AllValues.L1);
    } catch (IllegalStateException e) {
      android.util.Log.w(tag, e);
    }
    return results;
  }

  // Calls of configured APIs whose twin unboxes only some of their operands.
  // A separate class, so that a call rewritten with a primitive in an object
  // slot fails verification of this class only.
  public static class Operands {
    // describe(Object, MyLong) -> describe(Object, long): the Object operand
    // keeps the wrapper.
    public static long wrapperInObjectSlot(Receiver r) {
      return r.describe(AllValues.L1, AllValues.L1);
    }

    // sum(MyLong, MyLong) -> sum(long, long), with the value of L5 unknown:
    // the call stays wrapped.
    public static long oneUnknownOperand(Receiver r) {
      return r.sum(AllValues.L1, AllValues.L5);
    }

    public static long bothKnownOperands(Receiver r) {
      return r.sum(AllValues.L1, AllValues.L2);
    }

    // MyLong.plus(MyLong) -> MyLong.plus(long): the receiver stays a MyLong.
    public static long wrapperReceiver() {
      return AllValues.L3.plus(AllValues.L4);
    }

    public static long[] run() {
      Receiver r = new Receiver();
      return new long[] {
        wrapperInObjectSlot(r),
        oneUnknownOperand(r) - AllValues.L5.value,
        bothKnownOperands(r),
        wrapperReceiver(),
      };
    }
  }

  public static long[] runWithInterface() {
    Receiver r = new Receiver();
    long[] one = runMonitor(r);
    long[] two = runAnother(r);
    long[] result = Arrays.copyOf(one, one.length + two.length);
    System.arraycopy(two, 0, result, one.length, two.length);
    return result;
  }
}
