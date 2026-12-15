/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;

// Like `@DoNotStrip`: the test's member keep rule matches each annotated
// member; it does not keep the declaring class.
@Retention(RetentionPolicy.CLASS)
@interface KeptByRule {}

// Models a class that native code creates through JNI: a member keep rule
// matches its constructor, and Java code only tests the type and calls a
// method.
class NativeConstructed {
  int value;

  @KeptByRule
  NativeConstructed(long nativePointer) {
    value = (int) nativePointer;
  }

  public int value() {
    return value;
  }
}

// Java code calls a method on a NativeConstructedBase before it tests whether
// the object is a NativeConstructedChild, which only native code creates.
abstract class NativeConstructedBase {
  public abstract boolean isValid();
}

class NativeConstructedChild extends NativeConstructedBase {
  @KeptByRule
  NativeConstructedChild(long nativePointer) {}

  @Override
  public boolean isValid() {
    return true;
  }

  public int childValue() {
    return 2;
  }
}

// Like NativeConstructed, but code also names it with a class literal.
class DynamicallyNamedNativeConstructed {
  @KeptByRule
  DynamicallyNamedNativeConstructed(long nativePointer) {}

  public int value() {
    return 3;
  }
}

class NativeConstructedUser {
  public static int valueOf(Object o) {
    if (o instanceof NativeConstructed) {
      return ((NativeConstructed) o).value();
    }
    return -1;
  }

  public static int childValueOf(NativeConstructedBase b) {
    if (b.isValid() && b instanceof NativeConstructedChild) {
      return ((NativeConstructedChild) b).childValue();
    }
    return -1;
  }

  public static int dynamicValueOf(Object o) {
    if (o instanceof DynamicallyNamedNativeConstructed) {
      return ((DynamicallyNamedNativeConstructed) o).value();
    }
    return -1;
  }

  public static Class<?> dynamicallyNamed() {
    return DynamicallyNamedNativeConstructed.class;
  }
}
