/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

class ForNameRoot {
  public static Class<?> threeArgumentForName() throws ClassNotFoundException {
    return Class.forName(
        "ForNameThreeArgumentTarget", false, ForNameRoot.class.getClassLoader());
  }

  public static Class<?> arrayForName() throws ClassNotFoundException {
    return Class.forName("[LForNameArrayElement;");
  }
}

class ForNameThreeArgumentTarget {}

class ForNameArrayElement {}
