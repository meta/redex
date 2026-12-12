/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <sparta/ThreadPool.h>

#include <array>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <gtest/gtest.h>
#include <mutex>
#include <random>
#include <thread>

constexpr unsigned int NUM = 1000;

// Exposes how many threads wait for work, so a test can wait until they do.
class IdleCountingThreadPool : public sparta::ThreadPool<> {
 public:
  using sparta::ThreadPool<>::num_idle;
};

//==========
// Test for correctness
//==========

TEST(ThreadPoolTest, AsyncRunner) {
  sparta::ThreadPool<> thread_pool;
  sparta::AsyncRunner* async_runner = &thread_pool;
  std::condition_variable condition_variable;
  std::mutex mutex;
  size_t counter{0};
  auto f = [&](size_t) {
    std::lock_guard<std::mutex> lock_guard(mutex);
    if (++counter == NUM) {
      condition_variable.notify_one();
    }
  };
  for (size_t i = 0; i < NUM; i++) {
    async_runner->run_async(f, i);
  }
  std::unique_lock<std::mutex> unique_lock(mutex);
  condition_variable.wait(unique_lock, [&]() { return counter == NUM; });
}

TEST(ThreadPoolTest, ThreadPool) {
  sparta::ThreadPool<> thread_pool;
  for (size_t rounds = 0; rounds < 10; rounds++) {
    std::condition_variable condition_variable;
    std::mutex mutex;
    bool blocked{true};
    auto f = [&](size_t) {
      std::unique_lock<std::mutex> unique_lock(mutex);
      condition_variable.wait(unique_lock, [&]() { return !blocked; });
    };
    for (size_t i = 0; i < NUM; i++) {
      thread_pool.run_async(f, i);
    }
    ASSERT_EQ(NUM, thread_pool.size());

    {
      std::lock_guard<std::mutex> lock_guard(mutex);
      blocked = false;
    }
    condition_variable.notify_all();

    thread_pool.join();
    ASSERT_TRUE(thread_pool.empty());
  }
}

// Two runs in flight at once start two threads. Once both are idle, a new run
// goes to the one that became idle last.
TEST(ThreadPoolTest, runGoesToTheThreadThatBecameIdleLast) {
  IdleCountingThreadPool thread_pool;
  std::mutex mutex;
  std::condition_variable condition_variable;
  size_t released{0};
  auto wait_until_released = [&](size_t n) {
    std::unique_lock<std::mutex> unique_lock(mutex);
    condition_variable.wait(unique_lock, [&]() { return released >= n; });
  };
  auto release = [&](size_t n) {
    {
      std::lock_guard<std::mutex> lock_guard(mutex);
      released = n;
    }
    condition_variable.notify_all();
    while (thread_pool.num_idle() < n) {
      std::this_thread::yield();
    }
  };
  std::thread::id first;
  std::thread::id second;
  std::thread::id third;
  thread_pool.run_async([&]() {
    first = std::this_thread::get_id();
    wait_until_released(1);
  });
  thread_pool.run_async([&]() {
    second = std::this_thread::get_id();
    wait_until_released(2);
  });
  EXPECT_EQ(2, thread_pool.size());
  release(1);
  release(2);
  thread_pool.run_async([&]() { third = std::this_thread::get_id(); });
  thread_pool.join();
  EXPECT_NE(first, second);
  EXPECT_EQ(second, third);
}

TEST(ThreadPoolTest, exceptionPropagation) {
  sparta::ThreadPool<> thread_pool;
  thread_pool.run_async([]() { throw std::logic_error("exception!"); });

  ASSERT_THROW(thread_pool.join(), std::logic_error);
}

TEST(ThreadPoolTest, multipleExceptions) {
  sparta::ThreadPool<> thread_pool;

  for (int idx = 0; idx < NUM; ++idx) {
    thread_pool.run_async([]() { throw std::logic_error("exception!"); });
  }

  ASSERT_THROW(thread_pool.join(), std::logic_error);
}

TEST(ThreadPoolTest, joinRethrowsOnce) {
  sparta::ThreadPool<> thread_pool;
  thread_pool.run_async([]() { throw std::logic_error("exception!"); });

  ASSERT_THROW(thread_pool.join(), std::logic_error);
  // Neither the next join nor the destructor's may rethrow that exception; from
  // the destructor, that would terminate the process.
  thread_pool.run_async([]() {});
  ASSERT_NO_THROW(thread_pool.join());
}
