/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest;

import android.util.Property;
import java.lang.reflect.InvocationHandler;
import java.lang.reflect.Method;

interface I {
  public int foo(boolean b, int i, int j);
}

class A implements I {
  public int foo(boolean b, int i, int j) {
    // note the multiple potential result value flows
    return b ? i : j;
  }
}

abstract class B implements I {
  public abstract int foo(boolean b, int i, int j);
}

abstract class B1 extends B {
  public int foo(boolean b, int i, int j) {
    return i;
  }
}

abstract class B2 extends B {
  public int foo(boolean b, int i, int j) {
    return i;
  }
}

class C {
  private Object getThis() {
    return (C) this;
  }

  public C setSomething(int something) {
    return (C) getThis();
  }
}

class D {
  public D strongCast(Object value) {
    return (D) value;
  }
}

// `Property` and `InvocationHandler` have implementations outside the input.
// For example, the `get` of the `Property` behind `View.ALPHA` returns the
// view's alpha, not the view.
class IdentityProperty extends Property<Object, Object> {
  IdentityProperty() {
    super(Object.class, "identity");
  }

  @Override
  public Object get(Object object) {
    return object;
  }
}

class IdentityInvocationHandler implements InvocationHandler {
  @Override
  public Object invoke(Object proxy, Method method, Object[] args) {
    return proxy;
  }
}

class FrameworkCallers {
  static Object getProperty(Property<Object, Object> property, Object object) {
    return property.get(object);
  }

  static Object invokeHandler(InvocationHandler handler, Object proxy)
      throws Throwable {
    return handler.invoke(proxy, null, null);
  }
}

// ResultPropagationTest.noOptimizationsCallees marks every method of the
// classes below whose names start with `Unoptimizable` as `no_optimizations`.
class UnoptimizableIdentity {
  static Object identity(Object object) {
    return object;
  }
}

class Overridden {
  Object self(Object object) {
    return object;
  }
}

class UnoptimizableOverride extends Overridden {
  @Override
  Object self(Object object) {
    return object;
  }
}

class Identity {
  static Object identity(Object object) {
    return object;
  }
}

class NoOptimizationsCallers {
  static Object callUnoptimizable(Object object) {
    return UnoptimizableIdentity.identity(object);
  }

  static Object callOverridden(Overridden overridden, Object object) {
    return overridden.self(object);
  }

  static Object callOptimizable(Object object) {
    return Identity.identity(object);
  }
}

public class ResultPropagation {
  public class Test1 {
    int returns_none(I receiver, boolean b, int i, int j) {
      return receiver.foo(b, i, j);
    }
  }

  public class Test2 {
    int returns_none(A receiver, boolean b, int i, int j) {
      return receiver.foo(b, i, j);
    }
  }

  public class Test3 {
    int returns_3(B1 receiver, boolean b, int i, int j) {
      return receiver.foo(b, i, j);
    }
  }

  public class Test4 {
    int returns_3(B receiver, boolean b, int i, int j) {
      return receiver.foo(b, i, j);
    }
  }

  public class Test5 {
    Object returns_1(C receiver, int something) {
      // this requires analysis through a few hops, really exercising the
      // fixed point computation
      return receiver.setSomething(something);
    }
  }

  public class Test6 {
    D returns_none(D receiver, Object value) {
      // leveraging knowledge about the dataflow would produce unverifiable
      // code, so the transformation is not applied by default
      return receiver.strongCast(value);
    }
  }
}
