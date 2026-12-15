/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest;

import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;

interface Intf {
  public int get();
}

class Impl implements Intf{
  public int get() { return 42; }
}

class Helper {
// The following methods will be injected by the test. The reason
// is that javac doesn't compile the following code but it's type
// safe at bytecode level.
//
//   Object createIntf() {
//     return new Impl();
//   }

//   Intf retIntf() {
//     return createIntf();
//   }
}

// Overloads whose parameter type is a single-implementation interface. The
// test adds the default methods `Printer.print(GreetingImpl)` and
// `Sender.send(Message)`, which d8 would desugar for this test's min SDK.
interface Greeting {
  public String text();
}

class GreetingImpl implements Greeting {
  public String text() { return "hi"; }
}

interface Printer {}

class ConsolePrinter implements Printer {
  public String print(Greeting g) { return "console"; }
}

interface Message {
  public String body();
}

class MessageImpl implements Message {
  public String body() { return "message"; }
}

interface Sender {}

class EmailSender implements Sender {
  public String send(MessageImpl m) { return "email"; }
}

// `R` is the only implementation of both interfaces that declare it.
interface P {
  interface Q {
    class R implements P, Q {}
  }
}

// `Impl` is the only implementation of both interfaces that declare it.
// `AAA` makes SingleImpl remove `ZInner` in a later round than `AOuter`.
interface AOuter {
  void m(AOuter.ZInner x);

  interface AAA {
    void k(AOuter.ZInner z);
  }

  interface ZInner {
    class Impl implements AOuter, ZInner {
      public void m(ZInner x) {}
    }
  }
}

class AAAImpl implements AOuter.AAA {
  public void k(AOuter.ZInner z) {}
}

// `Impl3` is the only implementation of `Deep`, which declares it inside the
// class `Middle`.
interface Deep {
  class Middle {
    class Impl3 implements Deep {}
  }
}

// Class literals that annotation values and static field values name.
// Reflection reads them at runtime, so each named interface must stay.
@Retention(RetentionPolicy.RUNTIME)
@interface Names {
  Class<?> value();
}

@Retention(RetentionPolicy.RUNTIME)
@interface NamesAll {
  Class<?>[] value();
}

@Retention(RetentionPolicy.RUNTIME)
@interface NamesNested {
  Names value();
}

@Retention(RetentionPolicy.RUNTIME)
@interface NamesByDefault {
  Class<?> value() default DefaultNamed.class;
}

interface ClassNamed {}

class ClassNamedImpl implements ClassNamed {}

interface FieldNamed {}

class FieldNamedImpl implements FieldNamed {}

interface MethodNamed {}

class MethodNamedImpl implements MethodNamed {}

interface ParamNamed {}

class ParamNamedImpl implements ParamNamed {}

interface DefaultNamed {}

class DefaultNamedImpl implements DefaultNamed {}

interface StaticNamed {}

class StaticNamedImpl implements StaticNamed {}

@Names(ClassNamed.class)
class AnnotationUser {
  @Names(FieldNamed[].class) Object field;

  @NamesAll({MethodNamed.class})
  void method(@NamesNested(@Names(ParamNamed.class)) Object param) {}

  @NamesByDefault
  void byDefault() {}
}

class StaticUser {
  static final Class<?> NAMED = StaticNamed.class;
}

// `same(ComparedUser.class.getAnnotation(Names.class).value())` is false. If
// `ComparedImpl` took the place of `Compared` in `same`, it would be true.
interface Compared {}

class ComparedImpl implements Compared {}

@Names(ComparedImpl.class)
class ComparedUser {
  static boolean same(Class<?> c) {
    return c == Compared.class;
  }
}

// `Runner` stands for a class on the no_optimizations blocklist. `TaskImpl`,
// `JobImpl` and `ShapeImpl` are the only implementations of `Task`, `Job` and
// `Shape`.
interface Task {
  void run();
}

class TaskImpl implements Task {
  public void run() {}
}

interface Job {
  void run();
}

class JobImpl implements Job {
  public void run() {}
}

interface Shape {
  void run();
}

class ShapeImpl implements Shape {
  public void run() {}
}

@interface Uses {
  Class<?> value();
}

class Runner {
  static void runTask(Task task) {
    task.run();
  }

  static void runJob() {
    Job job = new JobImpl();
    job.run();
  }

  @Uses(Shape.class)
  static void usesShape() {}
}
