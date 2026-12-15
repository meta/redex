/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "PriorityThreadPoolDAGScheduler.h"

#include <sys/resource.h>

#include <atomic>
#include <charconv>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <exception>
#include <iostream>
#include <memory>
#include <numeric>
#include <vector>

// Runs PriorityThreadPoolDAGScheduler on work shaped like
// MultiMethodInliner's: a DAG of tasks, each of which adds four short tasks
// and a continuation, a last task that runs once those four are done. Prints
// the wall time of the whole run (computing priorities, running every
// callback, joining the pool) and the process's user and system CPU time, so
// that pool versions can be compared on the same fixed workload.
//
// Usage: priority-thread-pool-perf-test [tasks] (default 300000).

namespace {

// Busy work the optimizer cannot remove.
void burn(size_t iterations) {
  // NOLINTNEXTLINE(facebook-hte-Volatile): optimization barrier for benchmark
  volatile size_t sink = 0;
  for (size_t i = 0; i < iterations; ++i) {
    sink = sink + i;
  }
}

double seconds(const timeval& t) {
  return static_cast<double>(t.tv_sec) + static_cast<double>(t.tv_usec) / 1e6;
}

int run_benchmark(int argc, char** argv) {
  size_t n = 300000;
  if (argc > 2) {
    n = 0;
  } else if (argc == 2) {
    const char* end = argv[1] + std::strlen(argv[1]);
    const auto [ptr, ec] = std::from_chars(argv[1], end, n);
    if (ec != std::errc() || ptr != end) {
      n = 0;
    }
  }
  if (n == 0) {
    std::cerr << "usage: " << argv[0] << " [positive number of tasks]\n";
    return 1;
  }
  std::vector<size_t> tasks(n);
  std::iota(tasks.begin(), tasks.end(), size_t{0});
  // Each task's callbacks count into the task's own counter rather than one
  // counter for all tasks. The counters are single bytes, not padded, so the
  // counters of neighboring tasks share cache lines.
  auto callbacks = std::make_unique<std::atomic<uint8_t>[]>(n);
  PriorityThreadPoolDAGScheduler<size_t> scheduler;
  scheduler.set_executor([&](size_t task) {
    burn(2000);
    callbacks[task].fetch_add(1, std::memory_order_relaxed);
    for (int i = 0; i < 4; ++i) {
      scheduler.augment(task, [&, task] {
        burn(200);
        callbacks[task].fetch_add(1, std::memory_order_relaxed);
      });
    }
    scheduler.augment(
        task,
        [&, task] {
          burn(200);
          callbacks[task].fetch_add(1, std::memory_order_relaxed);
        },
        /* continuation */ true);
  });
  for (size_t i = 1; i < n; ++i) {
    // Task i waits for task (i - 1) / 2, so the tasks form one binary tree of
    // depth ~log2(n).
    scheduler.add_dependency(i, (i - 1) / 2);
  }
  rusage before{};
  getrusage(RUSAGE_SELF, &before);
  const auto start = std::chrono::steady_clock::now();
  scheduler.run(tasks);
  const auto end = std::chrono::steady_clock::now();
  rusage after{};
  getrusage(RUSAGE_SELF, &after);
  for (size_t i = 0; i < n; ++i) {
    const auto count = callbacks[i].load();
    if (count != 6) {
      std::cerr << "task " << i << " recorded " << static_cast<int>(count)
                << " callback runs instead of 6\n";
      return 1;
    }
  }
  std::cout << n << " tasks, " << n * 6 << " callbacks: "
            << std::chrono::duration<double>(end - start).count() << " s wall, "
            << seconds(after.ru_utime) - seconds(before.ru_utime) << " s user, "
            << seconds(after.ru_stime) - seconds(before.ru_stime)
            << " s system\n";
  return 0;
}

} // namespace

int main(int argc, char** argv) {
  // An exception that reaches here is reported, and the benchmark exits with
  // an error.
  try {
    return run_benchmark(argc, argv);
  } catch (const std::exception& e) {
    std::cerr << "priority-thread-pool-perf-test: " << e.what() << "\n";
    return 1;
  }
}
