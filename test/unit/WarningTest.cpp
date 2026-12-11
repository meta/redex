/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <atomic>
#include <gtest/gtest.h>
#include <string>
#include <thread>
#include <vector>

#include "CppUtil.h"
#include "Warning.h"

namespace {

// The count the warning summary reports for non-jumbo strings, 0 if none.
size_t non_jumbo_string_count() {
  testing::internal::CaptureStderr();
  print_warning_summary();
  auto summary = testing::internal::GetCapturedStderr();
  const std::string prefix =
      "Optimization warning: Non-jumbo string encoded in jumbo opcode: ";
  auto pos = summary.find(prefix);
  return pos == std::string::npos
             ? 0
             : std::stoull(summary.substr(pos + prefix.size()));
}

} // namespace

// Warnings from concurrent threads are all counted.
TEST(WarningTest, countsWarningsFromSeveralThreads) {
  constexpr size_t kNumThreads = 8;
  constexpr size_t kWarningsPerThread = 10'000;
  const auto old_level = g_warning_level;
  auto restore_level = at_scope_exit([&] { g_warning_level = old_level; });
  g_warning_level = WARN_COUNT;
  const auto before = non_jumbo_string_count();
  {
    // The threads start warning only once all of them are running, so that
    // their warnings overlap.
    std::atomic<size_t> arrived{0};
    std::atomic<bool> go{false};
    std::vector<std::thread> threads;
    // Releases and joins the threads when the scope is left, also by an
    // exception.
    auto join_threads = at_scope_exit([&] {
      go.store(true);
      for (auto& thread : threads) {
        if (thread.joinable()) {
          thread.join();
        }
      }
    });
    threads.reserve(kNumThreads);
    for (size_t t = 0; t < kNumThreads; ++t) {
      threads.emplace_back([&arrived, &go]() {
        arrived.fetch_add(1);
        while (!go.load()) {
          std::this_thread::yield();
        }
        for (size_t i = 0; i < kWarningsPerThread; ++i) {
          opt_warn(NON_JUMBO_STRING, "%s\n", "s");
        }
      });
    }
    while (arrived.load() < kNumThreads) {
      std::this_thread::yield();
    }
    go.store(true);
  }
  EXPECT_EQ(non_jumbo_string_count() - before,
            kNumThreads * kWarningsPerThread);
}
