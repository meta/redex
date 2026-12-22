/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redex;

public class ConstClassBranches {

  public static int floop(int param) { return param; }

    public static class A {
    A() {}

    public static final Integer get(Class clazz) {
      if (clazz == java.util.Map.class) {
          return floop(1000);
      } else if (clazz == java.util.List.class) {
          return floop(1001);
      } else if (clazz == java.util.Set.class) {
          return floop(1002);
      } else if (clazz == java.util.Deque.class) {
          return floop(1003);
      } else if (clazz == java.util.Iterator.class) {
          return floop(1004);
      } else {
          return clazz == java.util.Collection.class ? floop(1005) : null;
      }
    }
  }


  public static class B {
    B() {}

    public static final Integer get(Class clazz) {
      if (clazz == java.util.Map.class) {
          return floop(1000);
      } else if (clazz == java.util.List.class) {
          return floop(1001);
      } else if (clazz == java.util.Set.class) {
          return floop(1002);
      } else if (clazz == java.util.Deque.class) {
          return floop(1003);
      } else {
        // c is used on both paths so that D8 keeps its const-class here, as an
        // extra load in the chain, instead of sinking it into a single leaf.
        Class c = java.lang.StringBuilder.class;
        if (clazz == java.util.Iterator.class) {
          return floop(1004 + c.getName().substring(1).length());
        } else if (clazz == java.util.Collection.class) {
          return floop(1005);
        } else {
          return c.isInterface() ? floop(1006) : null;
        }
      }
    }
  }

  public static class Duplicates {
    Duplicates() {}

    public static final Integer get(Class clazz) {
      if (clazz == java.util.Map.class) {
          return floop(1000);
      } else if (clazz == java.util.List.class) {
          return floop(1001);
      } else if (clazz == java.util.Set.class) {
          return floop(1002);
      } else if (clazz == java.util.Deque.class) {
          return floop(1003);
      } else if (clazz == java.util.Iterator.class) {
          return floop(1004);
      } else if (clazz == java.util.Map.class) {
        return floop(999);
      } else {
          return clazz == java.util.Collection.class ? floop(1005) : null;
      }
    }
  }

  public static class Complicated {
    Complicated() {}

    public static final Integer get(Class clazz, String s) {
      if ("a".equals(s)) {
          if (clazz == java.util.Map.class) {
              // See if this is the same block of code as the below case.
              return floop(1000);
          } else if (clazz == java.util.List.class) {
              return floop(1);
          } else if (clazz == java.util.Set.class) {
              return floop(2);
          } else if (clazz == java.util.Deque.class) {
              return floop(3);
          } else if (clazz == java.util.Iterator.class) {
              return floop(4);
          } else {
              return clazz == java.util.Collection.class ? floop(5) : null;
          }
      }
      if (clazz == java.util.Date.class) {
          return floop(1000);
      } else if (clazz == java.util.List.class) {
          return floop(1001);
      } else if (clazz == java.util.Set.class) {
          return floop(1002);
      } else if (clazz == java.util.Deque.class) {
          return floop(1003);
      } else if (clazz == java.util.Iterator.class) {
          return floop(1004);
      } else {
          return clazz == java.util.Collection.class ? floop(1005) : null;
      }
    }
  }
}
