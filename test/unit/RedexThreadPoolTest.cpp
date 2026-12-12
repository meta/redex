/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ThreadPool.h"

#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdlib>
#include <exception>
#include <gtest/gtest.h>
#include <mutex>
#include <stdexcept>
#include <string_view>

#include "PriorityThreadPool.h"
#include "WorkQueue.h"

// While a redex_thread_pool::ThreadPool exists, every WorkQueue and
// PriorityThreadPool runs its workers on the pool's threads.
class RedexThreadPoolTest : public ::testing::Test {
 protected:
  void SetUp() override { redex_thread_pool::ThreadPool::create(); }
  void TearDown() override { redex_thread_pool::ThreadPool::destroy(); }
};

// A work queue run from a pool thread starts its own workers on the pool as
// well. Both outer workers wait until both run, so neither pool thread is idle
// when an inner queue starts its first worker, which then needs a third thread.
TEST_F(RedexThreadPoolTest, NestedWorkQueuesRunOnThePool) {
  constexpr size_t kOuter = 2;
  constexpr size_t kInner = 100;
  std::atomic<size_t> sum{0};
  std::mutex mutex;
  std::condition_variable all_outer_running;
  size_t outer_running{0};
  workqueue_run_for<size_t>(
      0,
      kOuter,
      [&](size_t) {
        {
          std::unique_lock<std::mutex> lock(mutex);
          ++outer_running;
          all_outer_running.notify_all();
          ASSERT_TRUE(
              all_outer_running.wait_for(lock, std::chrono::seconds(60), [&] {
                return outer_running == kOuter;
              }));
        }
        workqueue_run_for<size_t>(
            0, kInner, [&](size_t i) { sum += i; }, /* num_threads */ 2);
      },
      /* num_threads */ 2);
  EXPECT_EQ(sum.load(), kOuter * (kInner * (kInner - 1) / 2));
  EXPECT_GE(redex_thread_pool::ThreadPool::get_instance()->size(), 3u);
}

TEST_F(RedexThreadPoolTest, PriorityThreadPoolRunsOnThePool) {
  std::atomic<size_t> ran{0};
  PriorityThreadPool pool(4);
  for (int priority = 0; priority < 100; ++priority) {
    pool.post(priority, [&ran] { ++ran; });
  }
  pool.join();
  EXPECT_EQ(ran.load(), 100u);
  EXPECT_EQ(redex_thread_pool::ThreadPool::get_instance()->size(), 4u);
}

// A priority pool created by a work queue worker runs its workers on the pool
// too. The outer worker stays busy until the priority pool is joined, so the
// priority pool's two workers need two more threads.
TEST_F(RedexThreadPoolTest, PriorityThreadPoolInsideWorkQueueRunsOnThePool) {
  std::atomic<size_t> ran{0};
  workqueue_run_for<size_t>(
      0,
      1,
      [&](size_t) {
        PriorityThreadPool pool(2);
        for (int priority = 0; priority < 10; ++priority) {
          pool.post(priority, [&ran] { ++ran; });
        }
        pool.join();
      },
      /* num_threads */ 1);
  EXPECT_EQ(ran.load(), 10u);
  EXPECT_EQ(redex_thread_pool::ThreadPool::get_instance()->size(), 3u);
}

using RedexThreadPoolDeathTest = RedexThreadPoolTest;

// What `std::terminate` prints depends on the C++ runtime: libredex's
// terminate handler prints a backtrace, then calls the runtime's. So the
// death test installs its own handler, which exits with this code when it
// sees the work item's exception.
constexpr int kWorkItemExceptionExitCode = 42;

// The pool stores an exception that escapes a worker; a PriorityThreadPool
// work item that throws must still end the process instead of leaving `join`
// waiting for the item forever.
TEST_F(RedexThreadPoolDeathTest, PriorityThreadPoolWorkItemThrowTerminates) {
  ::testing::FLAGS_gtest_death_test_style = "threadsafe";
  EXPECT_EXIT(
      {
        std::set_terminate([] {
          int exit_code = 1;
          if (auto exception = std::current_exception()) {
            try {
              std::rethrow_exception(exception);
            } catch (const std::runtime_error& e) {
              if (std::string_view(e.what()) == "work item failed") {
                exit_code = kWorkItemExceptionExitCode;
              }
            } catch (...) {
            }
          }
          std::_Exit(exit_code);
        });
        PriorityThreadPool pool(2);
        pool.post(0, [] { throw std::runtime_error("work item failed"); });
        pool.join();
      },
      ::testing::ExitedWithCode(kWorkItemExceptionExitCode),
      "");
}
