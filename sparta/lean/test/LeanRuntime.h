/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstdint>
#include <cstdlib>

#include <lean/lean.h>

extern "C" void lean_initialize_runtime_module();

namespace lean_sparta_test {

// Starts the Lean runtime and runs `initialize_module`, the initializer of
// the one export module the test binary links, once per process. A panic in
// Lean exits the process, instead of going on with the default value
// `panic!` returns, so an argument the interface rejects cannot pass
// unnoticed.
inline void initialize_lean_once(
    lean_object* (*initialize_module)(uint8_t builtin)) {
  static const bool initialized = [initialize_module] {
    lean_initialize_runtime_module();
    lean_set_exit_on_panic(true);
    lean_object* result = initialize_module(/* builtin */ 1);
    if (!lean_io_result_is_ok(result)) {
      lean_io_result_show_error(result);
      std::abort();
    }
    lean_dec_ref(result);
    lean_io_mark_end_initialization();
    return true;
  }();
  (void)initialized;
}

} // namespace lean_sparta_test
