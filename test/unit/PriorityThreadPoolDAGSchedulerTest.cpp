/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "PriorityThreadPoolDAGScheduler.h"

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <memory>
#include <numeric>
#include <random>
#include <vector>

// The DAG scheduler on the pool runs each task once, each of its augmentations
// once, including augmentations that an augmentation adds, and then each of its
// continuations once, after the task and all its augmentations; and it finishes
// all of that before any dependent runs. A task has zero to three
// augmentations, the first of which adds one more, and zero, one or three
// continuations. Task ids are shuffled, so a dependency's id may be larger than
// its dependent's, and the tasks are handed to the scheduler in shuffled order.
TEST(PriorityThreadPoolDAGSchedulerTest, keepsDependencyOrder) {
  // Counting the augmentation that the first one adds.
  auto augmentation_count = [](size_t task) -> uint32_t {
    const auto k = static_cast<uint32_t>(task % 4);
    return k > 0 ? k + 1 : 0;
  };
  auto continuation_count = [](size_t task) -> uint32_t {
    constexpr std::array<uint32_t, 3> counts = {0, 1, 3};
    return counts[(task / 4) % counts.size()];
  };
  auto all_bits = [](uint32_t count) { return (uint32_t(1) << count) - 1; };
  for (int threads : {1, 2, 5, 48}) {
    const size_t n = 3000;
    std::mt19937 rng(threads);
    std::vector<size_t> id(n);
    std::iota(id.begin(), id.end(), 0);
    std::shuffle(id.begin(), id.end(), rng);
    // The task at position i depends on up to three tasks at earlier
    // positions.
    std::vector<std::vector<size_t>> deps(n);
    for (size_t i = 1; i < n; ++i) {
      auto& task_deps = deps[id[i]];
      const size_t k = rng() % 4;
      for (size_t j = 0; j < k; ++j) {
        const size_t d = id[rng() % i];
        if (std::find(task_deps.begin(), task_deps.end(), d) ==
            task_deps.end()) {
          task_deps.push_back(d);
        }
      }
    }
    // Each augmentation and each continuation of a task sets its own bit when
    // it finishes.
    auto executed = std::make_unique<std::atomic<bool>[]>(n);
    auto augmentation_bits = std::make_unique<std::atomic<uint32_t>[]>(n);
    auto continuation_bits = std::make_unique<std::atomic<uint32_t>[]>(n);
    auto finished = [&](size_t task) {
      return executed[task].load() &&
             augmentation_bits[task].load() ==
                 all_bits(augmentation_count(task)) &&
             continuation_bits[task].load() ==
                 all_bits(continuation_count(task));
    };
    std::atomic<size_t> violations{0};
    auto set_bit = [&violations](std::atomic<uint32_t>& bits, uint32_t bit) {
      const uint32_t mask = uint32_t(1) << bit;
      const uint32_t before = bits.fetch_or(mask);
      if ((before & mask) != 0) {
        violations++; // It ran twice.
      }
    };
    PriorityThreadPoolDAGScheduler<size_t> scheduler([](size_t) {}, threads);
    scheduler.set_executor([&](size_t task) {
      for (auto d : deps[task]) {
        if (!finished(d)) {
          violations++;
        }
      }
      const auto k = static_cast<uint32_t>(task % 4);
      for (uint32_t i = 0; i < k; ++i) {
        scheduler.augment(task, [&, task, i, k] {
          if (i == 0) {
            scheduler.augment(
                task, [&, task, k] { set_bit(augmentation_bits[task], k); });
          }
          set_bit(augmentation_bits[task], i);
        });
      }
      for (uint32_t i = 0; i < continuation_count(task); ++i) {
        scheduler.augment(
            task,
            [&, task, i] {
              if (!executed[task].load() ||
                  augmentation_bits[task].load() !=
                      all_bits(augmentation_count(task))) {
                violations++;
              }
              set_bit(continuation_bits[task], i);
            },
            /* continuation */ true);
      }
      // Set last, so a dependent or continuation that finds it set knows that
      // the executor has registered all of the task's work.
      const bool ran_before = executed[task].exchange(true);
      if (ran_before) {
        violations++; // The task ran twice.
      }
    });
    std::vector<size_t> tasks = id;
    std::shuffle(tasks.begin(), tasks.end(), rng);
    for (size_t task = 0; task < n; ++task) {
      for (auto d : deps[task]) {
        scheduler.add_dependency(task, d);
      }
    }
    scheduler.run(tasks);
    EXPECT_EQ(violations.load(), 0u) << threads << " threads";
    size_t unfinished = 0;
    for (size_t task = 0; task < n; ++task) {
      if (!finished(task)) {
        ++unfinished;
      }
    }
    EXPECT_EQ(unfinished, 0u) << threads << " threads";
  }
}
