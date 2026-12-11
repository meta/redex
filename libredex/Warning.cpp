/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "Warning.h"

#include <array>
#include <cstdarg>
#include <cstdio>

#include "AtomicStatCounter.h"

OptWarningLevel g_warning_level = NO_WARN;

constexpr std::array<const char*, 6> s_warning_text = {
#define OPT_WARN(warn, str) str,
    OPT_WARNINGS
#undef OPT_WARN
};

// Constant-initialized, so that warnings during static initialization count.
constinit std::array<AtomicStatCounter<size_t>, 6> s_warning_counts = {
#define OPT_WARN(...) AtomicStatCounter<size_t>(0),
    OPT_WARNINGS
#undef OPT_WARN
};

constexpr size_t kNumWarnings = s_warning_counts.size();

void opt_warn(OptWarning warn, const char* fmt, ...) {
  ++s_warning_counts[warn];
  if (g_warning_level == WARN_FULL) {
    va_list ap;
    va_start(ap, fmt);
    fprintf(stderr, "%s: ", s_warning_text[warn]);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
  }
}

void print_warning_summary() {
  if (g_warning_level != WARN_COUNT) {
    return;
  }
  for (size_t i = 0; i < kNumWarnings; i++) {
    size_t count = s_warning_counts[i];
    if (count > 0) {
      fprintf(stderr,
              "Optimization warning: %s: %zu occurrences\n",
              s_warning_text[i],
              count);
    }
  }
}
