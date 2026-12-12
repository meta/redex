/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <condition_variable>
#include <functional>
#include <mutex>
#include <optional>
#include <thread>
#include <utility>
#include <vector>

#include <sparta/Exceptions.h>

namespace sparta {

// The AsyncRunner provides a way to run work on a separate thread. The main
// thread will not wait for the work to finish; synchronization is up to the
// caller. Sufficiently many threads will get created so that work is never
// blocked.
class AsyncRunner {
 public:
  AsyncRunner() = default;

  template <class Function, class... Args>
  void run_async(Function&& f, Args&&... args) {
    run_async_bound(
        std::bind(std::forward<Function>(f), std::forward<Args>(args)...));
  }

  virtual ~AsyncRunner() = default;
  AsyncRunner(const AsyncRunner&) = delete;
  AsyncRunner& operator=(const AsyncRunner&) = delete;
  AsyncRunner(AsyncRunner&&) = delete;
  AsyncRunner& operator=(AsyncRunner&&) = delete;

 protected:
  virtual void run_async_bound(std::function<void()> bound_f) = 0;
};

// The ThreadPool provides an AsyncRunner in a way where threads get reused. A
// sufficient number of threads is going be to created to enable running all
// in-flight async runs concurrently. Destruction of the thread pool waits for
// all async work to finish, and joins all threads.
//
// An async run goes to the thread that became idle most recently, so repeated
// small batches of work keep reusing the same few threads. A pool grows to the
// largest number of async runs ever in flight at once, e.g. one thread per
// worker of each level of nested work queues.
//
// One non-worker thread calls `join()` at a time. No other non-worker may use
// the pool while it is being joined. Running tasks may submit more work during
// an explicit `join()`. If tasks can still call into the pool, join it before
// starting destruction; otherwise its destructor waits for the outstanding
// work.
template <class Thread = std::thread>
class ThreadPool : public AsyncRunner {
 public:
  ThreadPool() = default;

  // Number of spawned unjoined threads.
  size_t size() {
    std::lock_guard<std::mutex> lock(m_mutex);
    return m_threads.size();
  }

  // Returns true if there are no spawned unjoined threads.
  bool empty() { return size() == 0; }

  // Wait for all async work to finish. All threads are joined. If async work
  // threw since the last join, one of those exceptions is rethrown here, once:
  // a later join, such as the destructor's, does not rethrow it again.
  void join() {
    {
      std::unique_lock<std::mutex> lock(m_mutex);
      m_all_waiting_cv.wait(
          lock, [&]() { return m_idle.size() == m_threads.size(); });
      m_joining = true;
      for (auto* idle : m_idle) {
        idle->cv.notify_one();
      }
      m_idle.clear();
    }
    for (auto& thread : m_threads) {
      thread.join();
    }
    m_threads.clear();
    auto exception = std::exchange(m_exception, nullptr);
    m_joining = false;
    if (exception) {
      std::rethrow_exception(exception);
    }
  }

  // Destruction joins.
  ~ThreadPool() override { join(); }

  ThreadPool(const ThreadPool&) = delete;
  ThreadPool& operator=(const ThreadPool&) = delete;
  ThreadPool(ThreadPool&&) = delete;
  ThreadPool& operator=(ThreadPool&&) = delete;

 protected:
  // Number of threads waiting for work.
  size_t num_idle() {
    std::lock_guard<std::mutex> lock(m_mutex);
    return m_idle.size();
  }

  void run_async_bound(std::function<void()> bound_f) override {
    std::lock_guard<std::mutex> lock(m_mutex);
    SPARTA_RUNTIME_CHECK(!m_joining, internal_error());
    if (m_idle.empty()) {
      // Every thread can be idle at once; reserving here keeps `run` from
      // allocating when its thread becomes idle.
      m_idle.reserve(m_threads.size() + 1);
      m_threads.push_back(create_thread(std::move(bound_f)));
      return;
    }
    Idle* idle = m_idle.back();
    idle->work = std::move(bound_f);
    m_idle.pop_back();
    // Notify under the lock: `idle` lives in the frame of the thread it
    // wakes. Once the lock is released, that thread can run the work and,
    // when the pool is joined, return and destroy `idle`.
    idle->cv.notify_one();
  }

  virtual Thread create_thread(std::function<void()> bound_f) {
    return Thread(&ThreadPool::run, this, std::move(bound_f));
  }

  void run(std::function<void()> func) {
    Idle idle;
    while (true) {
      try {
        func();
      } catch (...) {
        std::unique_lock<std::mutex> lock(m_exception_mutex);
        m_exception = std::current_exception();
      }

      func = nullptr;
      {
        std::unique_lock<std::mutex> lock(m_mutex);
        m_idle.push_back(&idle);
        if (m_idle.size() == m_threads.size()) {
          m_all_waiting_cv.notify_one();
        }
        idle.cv.wait(lock, [&]() { return idle.work || m_joining; });
        if (!idle.work) {
          return;
        }
        func = std::move(*idle.work);
        idle.work.reset();
      }
    }
  }

 private:
  // A thread waiting for work: `run_async_bound` hands it `work`.
  struct Idle {
    std::condition_variable cv;
    std::optional<std::function<void()>> work;
  };

  std::mutex m_exception_mutex;
  std::exception_ptr m_exception;

  std::condition_variable m_all_waiting_cv;
  std::mutex m_mutex;
  std::vector<Thread> m_threads;
  // The waiting threads, the one that became idle last at the back.
  std::vector<Idle*> m_idle;
  bool m_joining{false};
};

} // namespace sparta
