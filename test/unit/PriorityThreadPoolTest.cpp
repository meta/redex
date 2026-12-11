/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "PriorityThreadPool.h"

#include <gtest/gtest.h>

#include <algorithm>
#include <atomic>
#include <charconv>
#include <chrono>
#include <condition_variable>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <memory>
#include <mutex>
#include <thread>
#include <vector>

#include "CppUtil.h"
#include "Debug.h"
#include "RedexException.h"

namespace {

// The positive number in environment variable `name`, or `default_value`
// when it is not set.
size_t env_count(const char* name, size_t default_value) {
  const char* env = std::getenv(name);
  if (env == nullptr) {
    return default_value;
  }
  const char* end = env + std::strlen(env);
  size_t value = 0;
  const auto [ptr, ec] = std::from_chars(env, end, value);
  always_assert_log(ec == std::errc() && ptr == end && value > 0,
                    "%s must be a positive number, not \"%s\"", name, env);
  return value;
}

// Aborts the test process if it is still alive after the time limit, so that
// a hang fails the test instead of blocking the test run.
class Watchdog {
 public:
  explicit Watchdog(std::chrono::seconds limit)
      : m_thread([this, limit] {
          std::unique_lock<std::mutex> lock{m_mutex};
          if (!m_condition.wait_for(lock, limit, [this] { return m_done; })) {
            std::cerr << "Did not finish within " << limit.count() << " s\n";
            std::abort();
          }
        }) {}

  Watchdog(const Watchdog&) = delete;
  Watchdog& operator=(const Watchdog&) = delete;

  ~Watchdog() {
    {
      std::lock_guard<std::mutex> lock{m_mutex};
      m_done = true;
    }
    m_condition.notify_one();
    m_thread.join();
  }

 private:
  std::mutex m_mutex;
  std::condition_variable m_condition;
  bool m_done{false};
  std::thread m_thread;
};

} // namespace

// Every posted work item runs exactly once, including work posted by work
// items. Each item counts its own runs, so a lost item and a duplicated one
// cannot cancel out.
TEST(PriorityThreadPoolTest, runsEveryItemOnceIncludingWorkPostedByWork) {
  constexpr int kItems = 1000;
  // Item i posts item kItems + i when i % 3 == 0.
  std::vector<std::atomic<int>> runs(2 * size_t{kItems});
  PriorityThreadPool pool(8);
  for (int i = 0; i < kItems; ++i) {
    pool.post(i % 7, [&pool, &runs, i] {
      runs[i]++;
      if (i % 3 == 0) {
        pool.post(i % 5, [&runs, i] { runs[kItems + i]++; });
      }
    });
  }
  pool.join();
  for (int i = 0; i < 2 * kItems; ++i) {
    const bool posted = i < kItems || (i - kItems) % 3 == 0;
    EXPECT_EQ(runs[i].load(), posted ? 1 : 0) << "item " << i;
  }
}

// Priorities are signed integers; work items of equal priority run in the
// order they were posted.
TEST(PriorityThreadPoolTest, singleThreadRunsHighestPriorityFirst) {
  // (priority, posting position) of each work item, in the order they ran.
  std::vector<std::pair<int, int>> order;
  std::atomic<bool> go{false};
  PriorityThreadPool pool(1);
  // Keep the only thread busy until everything else is queued.
  pool.post(100, [&go] {
    while (!go.load()) {
      std::this_thread::yield();
    }
  });
  const std::vector<int> priorities{3, -1, 4, 0, 5, -9, 2, 6, 0, -1};
  for (int i = 0; i < static_cast<int>(priorities.size()); ++i) {
    pool.post(priorities[i], [&order, priority = priorities[i], i] {
      order.emplace_back(priority, i);
    });
  }
  go = true;
  pool.join();
  const std::vector<std::pair<int, int>> expected{
      {6, 7}, {5, 4}, {4, 2},  {3, 0},  {2, 6},
      {0, 3}, {0, 8}, {-1, 1}, {-1, 9}, {-9, 5}};
  EXPECT_EQ(order, expected);
}

TEST(PriorityThreadPoolTest, waitThenPostMore) {
  std::atomic<size_t> count{0};
  PriorityThreadPool pool(4);
  for (int round = 0; round < 3; ++round) {
    for (int i = 0; i < 100; ++i) {
      pool.post(i, [&count] { count++; });
    }
    pool.wait();
    EXPECT_EQ(count.load(), static_cast<size_t>(100 * (round + 1)));
  }
  pool.join();
}

// `wait` also waits for work that running work items post.
TEST(PriorityThreadPoolTest, waitWaitsForWorkPostedByWork) {
  std::atomic<bool> child_finished{false};
  PriorityThreadPool pool(2);
  for (int round = 0; round < 20; ++round) {
    child_finished = false;
    pool.post(0, [&pool, &child_finished] {
      pool.post(0, [&child_finished] {
        std::this_thread::sleep_for(std::chrono::milliseconds(5));
        child_finished = true;
      });
    });
    pool.wait();
    EXPECT_TRUE(child_finished.load()) << "round " << round;
  }
  pool.join();
}

// `wait` must not return before the work posted before it has finished, also
// when a worker takes the last work item just as `wait` checks whether work is
// left. That moment is short, so the test repeats it many times; set
// PRIORITY_THREAD_POOL_WAIT_ITERATIONS to repeat it more.
TEST(PriorityThreadPoolTest, waitReturnsOnlyAfterPostedWorkFinished) {
  const size_t iterations =
      env_count("PRIORITY_THREAD_POOL_WAIT_ITERATIONS", 10000);
  for (size_t threads : {1, 2}) {
    PriorityThreadPool pool(threads);
    bool early = false;
    for (size_t i = 0; i < iterations && !early; ++i) {
      std::atomic<bool> finished{false};
      pool.post(0, [&finished] { finished = true; });
      pool.wait();
      if (!finished.load()) {
        early = true;
        // Keep `finished` alive until the work item has run or the pool has
        // dropped it.
        pool.join();
      }
    }
    if (!early) {
      pool.join();
    }
    EXPECT_FALSE(early) << threads << " threads";
  }
}

// Destroying a work item may post more work, so `wait` must not return before
// a work item has been destroyed. `wait` starts once the work item's
// destructor has begun, and the destructor gives an early `wait` time to
// return.
TEST(PriorityThreadPoolTest, waitReturnsOnlyAfterFinishedWorkIsDestroyed) {
  std::atomic<bool> destroying{false};
  std::atomic<bool> waited{false};
  std::atomic<bool> waited_during_destruction{false};
  std::atomic<bool> ran{false};
  PriorityThreadPool pool(1);
  auto post_when_destroyed = [&](int* p) {
    destroying = true;
    delete p;
    const auto deadline =
        std::chrono::steady_clock::now() + std::chrono::milliseconds(100);
    while (!waited.load() && std::chrono::steady_clock::now() < deadline) {
      std::this_thread::yield();
    }
    waited_during_destruction = waited.load();
    pool.post(0, [&ran] { ran = true; });
  };
  // Only the work item owns the pointer, so destroying it calls the deleter.
  pool.post(0, [p = std::shared_ptr<int>(new int(0), post_when_destroyed)] {});
  while (!destroying.load()) {
    std::this_thread::yield();
  }
  pool.wait();
  waited = true;
  EXPECT_TRUE(ran.load());
  pool.join();
  EXPECT_FALSE(waited_during_destruction.load());
}

// `join` with new work allowed also waits for work that a work item's
// destructor posts; the destructor gives an early `join` time to return.
TEST(PriorityThreadPoolTest, joinRunsWorkPostedByAWorkItemsDestructor) {
  std::atomic<bool> ran{false};
  PriorityThreadPool pool(1);
  auto post_when_destroyed = [&](int* p) {
    delete p;
    std::this_thread::sleep_for(std::chrono::milliseconds(100));
    pool.post(0, [&ran] { ran = true; });
  };
  // Only the work item owns the pointer, so destroying it calls the deleter.
  pool.post(0, [p = std::shared_ptr<int>(new int(0), post_when_destroyed)] {});
  pool.join();
  EXPECT_TRUE(ran.load());
}

// Threads other than the workers post concurrently with each other.
TEST(PriorityThreadPoolTest, concurrentExternalPosters) {
  constexpr size_t kPosters = 8;
  constexpr size_t kPerPoster = 300;
  for (size_t threads : {1, 4, 32}) {
    std::vector<std::atomic<int>> runs(kPosters * kPerPoster);
    PriorityThreadPool pool(threads);
    for (int round = 1; round <= 20; ++round) {
      {
        std::vector<std::thread> posters;
        auto join_posters = at_scope_exit([&posters] {
          for (auto& poster : posters) {
            if (poster.joinable()) {
              poster.join();
            }
          }
        });
        posters.reserve(kPosters);
        for (size_t p = 0; p < kPosters; ++p) {
          posters.emplace_back([&pool, &runs, p] {
            for (size_t i = 0; i < kPerPoster; ++i) {
              pool.post(static_cast<int>((i + p) % 5),
                        [&runs, item = p * kPerPoster + i] { runs[item]++; });
            }
          });
        }
      }
      pool.wait();
      const auto wrong = std::count_if(
          runs.begin(), runs.end(),
          [round](const std::atomic<int>& r) { return r.load() != round; });
      EXPECT_EQ(wrong, 0) << threads << " threads, round " << round;
    }
    pool.join();
  }
}

// A pool constructed with no threads gets its threads later.
TEST(PriorityThreadPoolTest, threadsCanBeSetAfterConstruction) {
  std::atomic<size_t> count{0};
  PriorityThreadPool pool(0);
  pool.set_num_threads(3);
  for (int i = 0; i < 10; ++i) {
    pool.post(i, [&count] { count++; });
  }
  pool.join();
  EXPECT_EQ(count.load(), 10u);
}

// `join(false)` closes the pool to new work as soon as it starts, also to
// work that running work items post, and still runs the work posted before
// it. On the only thread, a chain of high-priority work items each posts the
// next until a post fails. The low-priority marker is posted only once the
// chain runs, so a chain item is always queued ahead of it until `join(false)`
// has started and a post failed. With new work allowed, the chain would run
// forever and the watchdog would end the test.
TEST(PriorityThreadPoolTest, joinWithoutNewWorkRejectsPostsAndRunsQueuedWork) {
  Watchdog watchdog(std::chrono::seconds(60));
  std::atomic<bool> chain_started{false};
  std::atomic<bool> rejected{false};
  std::atomic<bool> marker_ran{false};
  PriorityThreadPool pool(1);
  std::function<void()> chain = [&] {
    chain_started = true;
    try {
      pool.post(2, chain);
    } catch (const RedexException&) {
      rejected = true;
    }
  };
  pool.post(2, chain);
  while (!chain_started.load()) {
    std::this_thread::yield();
  }
  pool.post(0, [&] {
    EXPECT_TRUE(rejected.load());
    marker_ran = true;
  });
  pool.join(/* allow_new_work */ false);
  EXPECT_TRUE(rejected.load());
  EXPECT_TRUE(marker_ran.load());
  EXPECT_THROW(pool.post(0, [] {}), RedexException);
}

// Idle workers take work from other workers' queues. One work item posts seven
// more, which go to its own worker's queue; all eight can run at once only if
// the other seven workers take them from that queue.
TEST(PriorityThreadPoolTest, idleWorkersTakeWorkPostedByAnotherWorker) {
  const size_t threads = 8;
  std::atomic<size_t> started{0};
  std::atomic<size_t> timed_out{0};
  const auto deadline =
      std::chrono::steady_clock::now() + std::chrono::seconds(30);
  PriorityThreadPool pool(threads);
  auto wait_for_all = [&] {
    started++;
    while (started.load() < threads) {
      if (std::chrono::steady_clock::now() > deadline) {
        timed_out++;
        return;
      }
      std::this_thread::yield();
    }
  };
  pool.post(0, [&] {
    for (size_t i = 1; i < threads; ++i) {
      pool.post(0, wait_for_all);
    }
    wait_for_all();
  });
  pool.join();
  EXPECT_EQ(timed_out.load(), 0u);
}

// A thread other than the workers posts a work item, which posts another one,
// while `join` shuts the pool down. The post fails, because the pool was shut
// down before it, or the pool stays open until both work items have run. The
// race is short, so the test repeats it many times with varying delays; set
// PRIORITY_THREAD_POOL_JOIN_RACE_ITERATIONS to repeat it more.
TEST(PriorityThreadPoolTest, postRacingJoinFailsOrRunsWithTheWorkItPosts) {
  const size_t iterations =
      env_count("PRIORITY_THREAD_POOL_JOIN_RACE_ITERATIONS", 2000);
  Watchdog watchdog(std::chrono::seconds(300));
  std::atomic<size_t> spins{0};
  auto spin = [&spins](size_t n) {
    for (size_t k = 0; k < n; ++k) {
      spins.fetch_add(1, std::memory_order_relaxed);
    }
  };
  size_t failed_posts = 0;
  for (size_t i = 0; i < iterations; ++i) {
    std::atomic<bool> ready{false};
    std::atomic<bool> go{false};
    std::atomic<bool> ran{false};
    std::atomic<bool> continuation_ran{false};
    bool failed = false;
    PriorityThreadPool pool(2);
    // Delays the poster in even iterations and `join` in odd ones.
    const size_t delay = (i / 2) % 64;
    std::thread poster([&] {
      ready = true;
      while (!go.load()) {
      }
      spin(i % 2 == 0 ? delay : 0);
      try {
        pool.post(0, [&] {
          ran = true;
          pool.post(0, [&] { continuation_ran = true; });
        });
      } catch (const RedexException&) {
        failed = true;
      }
    });
    while (!ready.load()) {
    }
    go = true;
    spin(i % 2 == 1 ? delay : 0);
    EXPECT_NO_THROW(pool.join()) << "iteration " << i;
    poster.join();
    if (failed) {
      ++failed_posts;
      EXPECT_FALSE(ran.load()) << "iteration " << i;
    } else {
      EXPECT_TRUE(ran.load()) << "iteration " << i;
      EXPECT_TRUE(continuation_ran.load()) << "iteration " << i;
    }
  }
  std::cerr << "postRacingJoinFailsOrRunsWithTheWorkItPosts: " << failed_posts
            << " of " << iterations << " posts failed\n";
}

// Posts that `join(false)` rejects leave the pool unchanged, so that a closed
// pool finishes its queued work and stops while other threads keep posting.
// A work item holds the only worker, with a marker queued behind it before the
// shutdown, until every poster has had a post rejected; the posters keep
// posting until `join` returns.
TEST(PriorityThreadPoolTest, rejectedPostsLetAClosedPoolFinish) {
  Watchdog watchdog(std::chrono::seconds(60));
  constexpr size_t kPosters = 4;
  std::atomic<bool> release{false};
  std::atomic<bool> joined{false};
  std::atomic<bool> marker_ran{false};
  std::atomic<size_t> accepted{0};
  std::atomic<size_t> rejecting_posters{0};
  std::atomic<size_t> ran{0};
  PriorityThreadPool pool(1);
  pool.post(0, [&release] {
    while (!release.load()) {
      std::this_thread::yield();
    }
  });
  pool.post(0, [&marker_ran] { marker_ran.store(true); });
  std::thread joiner([&] {
    pool.join(/* allow_new_work */ false);
    joined.store(true);
  });
  std::vector<std::thread> posters;
  posters.reserve(kPosters);
  for (size_t i = 0; i < kPosters; ++i) {
    posters.emplace_back([&] {
      bool rejected = false;
      while (!joined.load()) {
        try {
          pool.post(0, [&ran] { ran.fetch_add(1); });
          accepted.fetch_add(1);
        } catch (const RedexException&) {
          if (!rejected) {
            rejected = true;
            rejecting_posters.fetch_add(1);
          }
        }
      }
    });
  }
  while (rejecting_posters.load() < kPosters) {
    std::this_thread::yield();
  }
  release.store(true);
  joiner.join();
  for (auto& poster : posters) {
    poster.join();
  }
  EXPECT_TRUE(marker_ran.load());
  EXPECT_EQ(ran.load(), accepted.load());
}
