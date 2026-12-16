/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

class Base1 {
  int foo() { return 1; }
}
class Sub1 extends Base1 {
  static Sub1 createSub1() { return new Sub1(); }
  @Override
  int foo() {
    return 2;
  }
}
class SubSub1 extends Sub1 {
  static SubSub1 createSubSub1() { return new SubSub1(); }
  @Override
  int foo() {
    return 3;
  }
}

interface Intf1 {
  int bar();
}
class Impl1 implements Intf1 {
  static Intf1 createImpl1() { return new Impl1(); }
  @Override
  public int bar() {
    return 1;
  }
}
class Impl2Base implements Intf1 {
  @Override
  public int bar() {
    return 2;
  }
}
class Impl2 extends Impl2Base {
  static Intf1 createImpl2() { return new Impl2(); }
  @Override
  public int bar() {
    return 3;
  }
}

abstract class Base4 {
  abstract void foo();
}
class Intermediate4 extends Base4 {
  void foo() {
  }
}
class Sub4 extends Intermediate4 {
  void foo() {
  }
}

abstract class Base8 {
  abstract void foo();
}
class Native8 extends Base8 {
  native void foo();
}
class Sub8 extends Base8 {
  void foo() {
  }
}

class Dead {}
class Base5 {
  void foo() { new Dead(); }
}
class Sub5 extends Base5 {
  void foo() {}
}

class Base9 {
  int m() { return 1; }
}
class A9 extends Base9 {
  int m() { return 2; }
}
class B9 extends Base9 {
  int m() { return 3; }
}

public class TypeAnalysisRemoveUnreachableTest {
  public void typeAnalysisRMUTest1() {
    Base1 b = Sub1.createSub1();
    b.foo();
  }

  public void typeAnalysisRMUTest2() {
    Intf1 i = Impl1.createImpl1();
    i.bar();
    i = Impl2.createImpl2();
  }

  public void typeAnalysisRMUTest3() {
    Base1 b = Sub1.createSub1();
    SubSub1.createSubSub1();
    b.foo();
  }

  public void typeAnalysisRMUTest4() {
    new Intermediate4(); // must have a non-abstract foo() override
    Base4 b = new Sub4();
    b.foo();
  }

  public void typeAnalysisRMUTest5() {
    Base5 b = new Base5(); // Base5 is directly instantiated
    b = new Sub5();
    b.foo(); // Invokes Sub5.foo(). Sub4.foo() is not instance-callable.
  }

  public void typeAnalysisRMUTest8() {
    new Native8(); // its native foo() is the only override it has
    Base8 b = new Sub8();
    b.foo();
  }

  public void typeAnalysisRMUTest9() {
    callM9(new B9());
  }

  static int callM9(Base9 p) {
    Base9 a = new A9();
    return a.m();
  }
}
