/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "WorkQueue.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <gtest/gtest.h>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <vector>

#if defined(__linux__) && !defined(__ANDROID__)
#include <sched.h>
#endif

#include "Macros.h"
#include "RedexException.h"

constexpr unsigned int NUM_INTS = 1000;

TEST(WorkQueueTest, CacheAlignedVectorKeepsAccumulatorsAligned) {
  struct AccumulatorBase {
    int base_value{0};
  };
  struct Accumulator : AccumulatorBase {
    int value{0};
  };
  static_assert(!std::is_standard_layout_v<Accumulator>);

  std::vector<CacheAligned<Accumulator>> slots(16, Accumulator{});
  for (auto& slot : slots) {
    Accumulator& acc = slot;
    EXPECT_EQ(0u, reinterpret_cast<std::uintptr_t>(&slot) % CACHE_LINE_SIZE);
    EXPECT_EQ(0u, reinterpret_cast<std::uintptr_t>(&acc) % CACHE_LINE_SIZE);
  }
}

TEST(WorkQueueTest, DefaultNumThreadsPrefersAffinity) {
  EXPECT_EQ(16, redex_parallel::impl::default_num_threads(16, 32));
  EXPECT_EQ(32, redex_parallel::impl::default_num_threads(0, 32));
  EXPECT_EQ(1, redex_parallel::impl::default_num_threads(0, 0));
}

TEST(WorkQueueTest, ParseMaxThreads) {
  EXPECT_EQ(36, redex_parallel::impl::parse_max_threads("36"));
  EXPECT_EQ(std::nullopt, redex_parallel::impl::parse_max_threads(""));
  EXPECT_EQ(std::nullopt, redex_parallel::impl::parse_max_threads("+36"));
  EXPECT_EQ(std::nullopt, redex_parallel::impl::parse_max_threads(" 36 "));
  EXPECT_EQ(std::nullopt, redex_parallel::impl::parse_max_threads("0"));
  EXPECT_EQ(std::nullopt, redex_parallel::impl::parse_max_threads("-1"));
  EXPECT_EQ(std::nullopt, redex_parallel::impl::parse_max_threads("invalid"));
  EXPECT_EQ(std::nullopt,
            redex_parallel::impl::parse_max_threads("36 trailing"));
}

TEST(WorkQueueDeathTest, DefaultNumThreadsReadsEnvironmentCap) {
#if defined(__linux__) && !defined(__ANDROID__)
  cpu_set_t cpus;
  CPU_ZERO(&cpus);
  ASSERT_EQ(0, sched_getaffinity(0, sizeof(cpus), &cpus));
  if (CPU_COUNT(&cpus) <= 1) {
    GTEST_SKIP() << "The cap cannot narrow a one-CPU affinity mask";
  }

  ::testing::FLAGS_gtest_death_test_style = "threadsafe";
  EXPECT_EXIT(
      {
        if (setenv("REDEX_MAX_THREADS", "1", /* overwrite */ 1) != 0) {
          std::_Exit(2);
        }
        std::_Exit(redex_parallel::default_num_threads() == 1 ? 0 : 1);
      },
      ::testing::ExitedWithCode(0), "");
#endif
}

TEST(WorkQueueDeathTest, DefaultNumThreadsRejectsInvalidEnvironmentCap) {
#if defined(__linux__) && !defined(__ANDROID__)
  ::testing::FLAGS_gtest_death_test_style = "threadsafe";
  EXPECT_EXIT(
      {
        if (setenv("REDEX_MAX_THREADS", "invalid", /* overwrite */ 1) != 0) {
          std::_Exit(2);
        }
        try {
          (void)redex_parallel::default_num_threads();
        } catch (const RedexException&) {
          std::_Exit(0);
        }
        std::_Exit(1);
      },
      ::testing::ExitedWithCode(0), "");
#endif
}

//==========
// Test for correctness. Duplicate of `sparta::WorkQueue` to check that the
// Redex layer is functional.
//==========

TEST(WorkQueueTest, EmptyQueue) {
  std::atomic<size_t> inv{0};
  auto wq = workqueue_foreach<std::string>(
      [&inv](const std::string& a ATTRIBUTE_UNUSED) {
        inv += 1;
        return 0;
      });
  wq.run_all();
  EXPECT_EQ(0u, inv.load());
}

TEST(WorkQueueTest, EmptyQueueRun) {
  std::atomic<size_t> inv{0};
  workqueue_run<std::string>(
      [&inv](const std::string& a ATTRIBUTE_UNUSED) { inv += 1; },
      std::vector<std::string>{});
  EXPECT_EQ(0u, inv.load());
}

TEST(WorkQueueTest, foreachTest) {
  std::array<int, NUM_INTS> array{};

  auto wq = workqueue_foreach<int*>([](int* a) { (*a)++; });

  for (int idx = 0; idx < NUM_INTS; ++idx) {
    wq.add_item(&array[idx]);
  }
  wq.run_all();

  for (const auto& e : array) {
    EXPECT_EQ(1, e);
  }
}

TEST(WorkQueueTest, RunTest) {
  std::array<int, NUM_INTS> array{};

  std::vector<int*> items;
  items.reserve(NUM_INTS);
  std::transform(array.begin(), array.end(), std::back_inserter(items),
                 [](auto& i) { return &i; });

  workqueue_run<int*>([](int* a) { (*a)++; }, items);

  for (const auto& e : array) {
    EXPECT_EQ(1, e);
  }
}

TEST(WorkQueueTest, interal) {
  std::array<int, NUM_INTS> array{};

  workqueue_run_for<int>(0, NUM_INTS, [&array](int i) { array[i]++; });

  for (const auto& e : array) {
    EXPECT_EQ(1, e);
  }
}

TEST(WorkQueueTest, singleThreadTest) {
  int array[NUM_INTS] = {0};

  auto wq = workqueue_foreach<int*>([](int* a) { (*a)++; }, 1);

  for (int idx = 0; idx < NUM_INTS; ++idx) {
    wq.add_item(&array[idx]);
  }
  wq.run_all();
  for (int idx = 0; idx < NUM_INTS; ++idx) {
    ASSERT_EQ(1, array[idx]);
  }
}

// Check that we can dynamically adding work items during execution.
TEST(WorkQueueTest, checkDynamicallyAddingTasks) {
  constexpr size_t num_threads{3};
  auto results = std::make_unique<int[]>(num_threads);
  auto wq = workqueue_foreach<int>(
      [&](sparta::WorkerState<int>* worker_state, int a) {
        if (a > 0) {
          worker_state->push_task(a - 1);
          results[worker_state->worker_id()] += a;
        }
      },
      num_threads,
      /*push_tasks_while_running=*/true);
  wq.add_item(10);
  wq.run_all();

  size_t result{0};
  for (size_t i = 0; i < num_threads; ++i) {
    result += results[i];
  }

  // 10 + 9 + ... + 1 + 0 = 55
  EXPECT_EQ(55, result);
}

// Each slot gets the value computed for its index, whatever the number of
// threads, including more threads than items and no items at all.
TEST(WorkQueueTest, mapKeepsIndexOrder) {
  for (size_t num_threads : {1, 2, 3, 8}) {
    for (size_t n : {0, 1, 5, 1000}) {
      auto squares = workqueue_map<size_t>(
          n, [](size_t i, size_t& slot) { slot = i * i; }, num_threads);
      ASSERT_EQ(squares.size(), n);
      for (size_t i = 0; i < n; ++i) {
        EXPECT_EQ(squares[i], i * i) << num_threads << " threads";
      }
    }
  }
}

// `fill` sees each index exactly once, also with more threads than items.
TEST(WorkQueueTest, mapFillsEachIndexOnce) {
  for (size_t num_threads : {1, 3, 8}) {
    for (size_t n : {1, 2, 1000}) {
      auto visits = std::make_unique<std::atomic<size_t>[]>(n);
      workqueue_map<size_t>(
          n,
          [&visits](size_t i, size_t& /* slot */) {
            visits[i].fetch_add(1, std::memory_order_relaxed);
          },
          num_threads);
      for (size_t i = 0; i < n; ++i) {
        EXPECT_EQ(visits[i].load(), 1u) << i << " with " << num_threads;
      }
    }
  }
}

// A slot that `fill` leaves alone stays value-initialized, and a slot can
// hold a type that can only be moved.
TEST(WorkQueueTest, mapLeavesUntouchedSlotsEmpty) {
  auto texts = workqueue_map<std::string>(
      NUM_INTS,
      [](size_t i, std::string& slot) {
        if (i % 2 == 0) {
          slot = std::to_string(i);
        }
      },
      /* num_threads */ 4);
  for (size_t i = 0; i < NUM_INTS; ++i) {
    EXPECT_EQ(texts[i], i % 2 == 0 ? std::to_string(i) : "");
  }
  auto boxes = workqueue_map<std::unique_ptr<size_t>>(
      NUM_INTS,
      [](size_t i, std::unique_ptr<size_t>& slot) {
        slot = std::make_unique<size_t>(i);
      },
      /* num_threads */ 4);
  for (size_t i = 0; i < NUM_INTS; ++i) {
    ASSERT_NE(boxes[i], nullptr);
    EXPECT_EQ(*boxes[i], i);
  }
}

namespace {

// Counts its instances and the calls made on each instance. It can be neither
// copied nor moved, so every call is made on an instance that it counted.
struct CountingPlus {
  inline static std::atomic<size_t> constructions{0};
  // The instance destroyed last, and how many calls were made on it.
  inline static std::atomic<const CountingPlus*> last_destroyed{nullptr};
  inline static std::atomic<size_t> last_destroyed_calls{0};
  mutable std::atomic<size_t> calls{0};
  CountingPlus() { constructions.fetch_add(1); }
  CountingPlus(const CountingPlus&) = delete;
  CountingPlus(CountingPlus&&) = delete;
  CountingPlus& operator=(const CountingPlus&) = delete;
  CountingPlus& operator=(CountingPlus&&) = delete;
  ~CountingPlus() {
    last_destroyed.store(this);
    last_destroyed_calls.store(calls.load());
  }
  void operator()(const int& addend, int* accumulator) const {
    calls.fetch_add(1);
    *accumulator += addend;
  }
};

// Counts its copies, which is how `workqueue_reduce` makes the workers'
// accumulators.
struct CopyCounted {
  inline static std::atomic<size_t> copies{0};
  size_t value{0};
  CopyCounted() = default;
  CopyCounted(const CopyCounted& other) : value(other.value) {
    copies.fetch_add(1);
  }
  CopyCounted(CopyCounted&&) noexcept = default;
  CopyCounted& operator=(const CopyCounted&) = default;
  CopyCounted& operator=(CopyCounted&&) noexcept = default;
  ~CopyCounted() = default;
};

// Records how many `CopyCounted` copies exist when it is constructed.
struct CopyRecordingPlus {
  inline static std::atomic<size_t> copies_at_construction{0};
  CopyRecordingPlus() {
    copies_at_construction.store(CopyCounted::copies.load());
  }
  void operator()(const CopyCounted& addend, CopyCounted* accumulator) const {
    accumulator->value += addend.value;
  }
};

} // namespace

// Every item is folded in exactly once, whatever the number of threads.
TEST(WorkQueueTest, reduceVisitsEveryItemOnce) {
  struct append {
    void operator()(const std::vector<int>& addend,
                    std::vector<int>* accumulator) const {
      accumulator->insert(accumulator->end(), addend.begin(), addend.end());
    }
  };
  std::vector<int> items(NUM_INTS);
  for (unsigned int idx = 0; idx < NUM_INTS; ++idx) {
    items[idx] = static_cast<int>(idx);
  }
  for (size_t num_threads : {1, 2, 3, 8}) {
    auto visited = workqueue_reduce<int, std::vector<int>, append>(
        [](int item, std::vector<int>& acc) { acc.push_back(item); },
        items,
        num_threads);
    std::sort(visited.begin(), visited.end());
    EXPECT_EQ(items, visited) << num_threads << " threads";
  }
}

// `init` is folded in exactly once, whatever the number of threads, also with
// no items.
TEST(WorkQueueTest, reduceFoldsInitOnce) {
  std::vector<int> items(NUM_INTS, 1);
  for (size_t num_threads : {1, 2, 3, 8}) {
    auto sum = workqueue_reduce<int, int>(
        [](int item, int& acc) { acc += item; }, items, num_threads,
        /* init */ 7);
    EXPECT_EQ(static_cast<int>(NUM_INTS) + 7, sum) << num_threads << " threads";
  }
  auto empty = workqueue_reduce<int, int>(
      [](int item, int& acc) { acc += item; }, std::vector<int>(),
      /* num_threads */ 4, /* init */ 7);
  EXPECT_EQ(7, empty);
}

// A custom `Reduce` folds the workers' accumulators; here it keeps the largest
// item. With `init` 1, adding the workers' maxima instead would give at least
// 1,000.
TEST(WorkQueueTest, reduceWithCustomReduce) {
  struct max_assign {
    void operator()(const int& addend, int* accumulator) const {
      *accumulator = std::max(*accumulator, addend);
    }
  };
  std::vector<int> items(NUM_INTS);
  for (unsigned int idx = 0; idx < NUM_INTS; ++idx) {
    items[idx] = static_cast<int>((idx * 7919) % NUM_INTS);
  }
  auto largest = workqueue_reduce<int, int, max_assign>(
      [](int item, int& acc) { acc = std::max(acc, item); }, items,
      /* num_threads */ 3, /* init */ 1);
  EXPECT_EQ(static_cast<int>(NUM_INTS) - 1, largest);
}

// `workqueue_reduce_with_reducer` gives `fn` the one instance that also folds
// the workers' accumulators: every call, from `fn` and from the fold, is made
// on that instance.
TEST(WorkQueueTest, reduceWithReducerGivesFnTheReduceThatFolds) {
  CountingPlus::constructions.store(0);
  CountingPlus::last_destroyed.store(nullptr);
  CountingPlus::last_destroyed_calls.store(0);
  std::atomic<const CountingPlus*> seen_by_fn{nullptr};
  std::atomic<bool> fn_saw_one_instance{true};
  std::vector<int> items(NUM_INTS, 1);
  auto sum = workqueue_reduce_with_reducer<int, int, CountingPlus>(
      [&](int item, int& acc, CountingPlus& reduce) {
        const CountingPlus* expected = nullptr;
        bool first = seen_by_fn.compare_exchange_strong(expected, &reduce);
        if (!first && expected != &reduce) {
          fn_saw_one_instance.store(false);
        }
        reduce(item, &acc);
      },
      items, /* num_threads */ 3, /* init */ 7);
  EXPECT_EQ(static_cast<int>(NUM_INTS) + 7, sum);
  EXPECT_EQ(CountingPlus::constructions.load(), 1u);
  EXPECT_TRUE(fn_saw_one_instance.load());
  EXPECT_EQ(CountingPlus::last_destroyed.load(), seen_by_fn.load());
  // One call per item, then one per worker's accumulator.
  EXPECT_EQ(CountingPlus::last_destroyed_calls.load(), NUM_INTS + 3);
}

// Every worker's accumulator, a copy of `Accumulator()`, exists before the
// `Reduce` is constructed, in both variants.
TEST(WorkQueueTest, reduceMakesTheAccumulatorsBeforeTheReduce) {
  std::vector<int> items(NUM_INTS, 1);
  for (size_t num_threads : {1, 3}) {
    CopyCounted::copies.store(0);
    CopyRecordingPlus::copies_at_construction.store(0);
    auto updated = workqueue_reduce<int, CopyCounted, CopyRecordingPlus>(
        [](int item, CopyCounted& acc) { acc.value += item; }, items,
        num_threads);
    EXPECT_EQ(updated.value, NUM_INTS);
    EXPECT_EQ(CopyRecordingPlus::copies_at_construction.load(), num_threads)
        << num_threads << " threads, workqueue_reduce";

    CopyCounted::copies.store(0);
    CopyRecordingPlus::copies_at_construction.store(0);
    auto reduced =
        workqueue_reduce_with_reducer<int, CopyCounted, CopyRecordingPlus>(
            [](int item, CopyCounted& acc, CopyRecordingPlus& reduce) {
              CopyCounted contribution;
              contribution.value = item;
              reduce(contribution, &acc);
            },
            items, num_threads);
    EXPECT_EQ(reduced.value, NUM_INTS);
    EXPECT_EQ(CopyRecordingPlus::copies_at_construction.load(), num_threads)
        << num_threads << " threads, workqueue_reduce_with_reducer";
  }
}

// `workqueue_reduce` constructs its `Reduce` only for the fold: no `fn` call
// sees an instance of it.
TEST(WorkQueueTest, reduceConstructsItsReduceAfterTheWork) {
  struct counted_plus {
    static std::atomic<size_t>& constructions() {
      static std::atomic<size_t> count{0};
      return count;
    }
    counted_plus() { constructions().fetch_add(1); }
    void operator()(const size_t& addend, size_t* accumulator) const {
      *accumulator += addend;
    }
  };
  counted_plus::constructions().store(0);
  std::vector<int> items(NUM_INTS, 1);
  auto seen = workqueue_reduce<int, size_t, counted_plus>(
      [](int /* item */, size_t& acc) {
        acc += counted_plus::constructions().load();
      },
      items, /* num_threads */ 3);
  EXPECT_EQ(seen, 0u);
  EXPECT_EQ(counted_plus::constructions().load(), 1u);
}
