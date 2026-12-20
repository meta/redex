/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest;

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
