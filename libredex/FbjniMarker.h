/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <string>
#include <vector>

#include "DeterministicContainers.h"
#include "DexClass.h"

class FbjniMarker {
 public:
  DexType* process_class_path(const std::string& class_path);
  DexField* process_field(DexType* type, const std::string& field_str);
  DexMethod* process_method(DexType* type, const std::string& method_str);
  DexType* process_exception(const std::string& class_path);

 private:
  // Converts a Java type name from a declaration to a type descriptor. A
  // non-primitive type must be named by the simple name of exactly one of the
  // `types` listed before the declaration; anything else aborts.
  std::string to_internal_type(std::string_view str);

  // The types listed so far, as `class_path` or in `exceptions`.
  UnorderedSet<DexType*> types;
};

// Each entry of an fbjni JSON config declares what native code reaches through
// JNI: a class, the fields and methods native code looks up by name, and the
// exception classes it throws. Native code throws each exception with a
// message, through fbjni's throwNewJavaException or JNI's ThrowNew; both create
// the exception with the `(Ljava/lang/String;)V` constructor that JNI finds in
// the class or, if the class declares none, in its nearest superclass. Native
// code needs each of these to exist under its original name, so each is kept as
// a `-keep` rule keeps it: neither deleted nor renamed.
void mark_native_classes_from_fbjni_configs(
    const std::vector<std::string>& json_files);
