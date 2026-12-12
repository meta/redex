/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <atomic>

#include <chrono>
#include <condition_variable>
#include <exception>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <queue>
#include <vector>

#include "Debug.h"
#include "Thread.h"
#include "ThreadPool.h"
#include "WorkQueue.h" // For redex_queue_exception_handler.

/*
 * Individual work items are posted with a priority:
 * - Each worker thread executes the work item with the highest priority in its
 *   own queue first, and takes work from the other threads' queues when its own
 *   is empty. Work items that a worker posts go to its own queue; other posts
 *   are spread over the queues in turn. With a single thread, work items with
 *   the highest priority are executed first. With several threads, priorities
 *   order work only within a queue, so a lower-priority item may run before a
 *   higher-priority one in another queue; callers must not rely on priority
 *   order across threads for correctness.
 * - Priorities are signed integers, allowing flexibility for negative
 *   priorities.
 *
 * Giving each thread its own queue keeps threads that post and take many
 * short work items from contending on a single lock.
 *
 * The design follows sparta's `WorkQueue`. Unlike `WorkQueue`, work items have
 * priorities, and threads other than the workers may post work while the pool
 * runs.
 *
 * The thread-pool must be initialized with a positive number of threads to be
 * functional.
 *
 * Work items run without any lock of the pool held, so a running item may
 * `post` more items until `join(false)` begins; `wait` returns only once no
 * item is pending or running, which includes items posted that way. A work
 * item is destroyed before it counts as done, so its destructor may `post`
 * too, under the same rule.
 *
 * A work item must not throw. An exception escaping one terminates the
 * process, whether the worker runs on a thread this pool starts itself or on
 * one of a redex_thread_pool::ThreadPool. So does failing to start a worker.
 * Under redex-all on Linux, a failed assertion on a worker thread terminates
 * the process before it throws (set_abort_if_not_this_thread in
 * DebugUtils.h).
 */
class PriorityThreadPool {
 private:
  // A work item lives on the heap, so that the queues move only pointers.
  // With libc++, moving a small `std::function` copies the callable and leaves
  // the source live, so moving the function itself would leave a copy to be
  // destroyed under a queue lock, or after the work item is uncounted.
  using WorkItem = std::unique_ptr<std::function<void()>>;
  struct alignas(CACHE_LINE_SIZE) Queue {
    std::mutex mutex;
    std::map<int, std::queue<WorkItem>> work_items;
    // How many work items the map holds, readable without the mutex.
    std::atomic<size_t> size{0};
  };
  std::vector<boost::thread> m_pool;
  size_t m_threads{0};
  std::unique_ptr<Queue[]> m_queues;
  // Each member below starts a new cache line, so that threads
  // updating one do not slow down threads reading another.
  alignas(CACHE_LINE_SIZE) std::atomic<size_t> m_next_queue{0};
  // Work items posted but not yet taken.
  alignas(CACHE_LINE_SIZE) std::atomic<size_t> m_pending_work_items{0};
  // The number of work items posted but not yet finished, plus kShutDown once
  // the pool is shut down. A work item is counted from before any thread can
  // take it until after it has run and been destroyed, so the count reaches
  // zero only when all work is done. Keeping both in one word lets `post`
  // count a work item and check for shutdown in one atomic step, and lets
  // `wait` shut the pool down only if nothing is unfinished, also in one step.
  static constexpr size_t kShutDown = size_t{1} << (sizeof(size_t) * 8 - 1);
  alignas(CACHE_LINE_SIZE) std::atomic<size_t> m_state{0};
  // Threads that are waiting for work.
  alignas(CACHE_LINE_SIZE) std::atomic<size_t> m_idle{0};
  // Guards m_running; the condition variables below wait on it.
  alignas(CACHE_LINE_SIZE) std::mutex m_mutex;
  size_t m_running{0};
  std::condition_variable m_work_condition;
  std::condition_variable m_done_condition;
  std::condition_variable m_not_running_condition;
  std::chrono::duration<double> m_waited_time{0};

  // The pool and queue of the worker thread running this code, if any.
  static inline thread_local const PriorityThreadPool* s_worker_pool{nullptr};
  static inline thread_local size_t s_worker_queue{0};

 public:
  // Creates an instance with a default number of threads
  PriorityThreadPool() {
    set_num_threads(redex_parallel::default_num_threads());
  }

  // Creates an instance with a custom number of threads
  explicit PriorityThreadPool(size_t num_threads) {
    set_num_threads(num_threads);
  }

  ~PriorityThreadPool() {
    // If the pool was created (>0 threads), `join` must be manually called
    // before the executor may be destroyed.
    always_assert(m_pending_work_items == 0);
    if (m_threads > 0) {
      always_assert(is_shut_down());
      always_assert(unfinished(m_state.load()) == 0);
    }
  }

  long get_waited_seconds() {
    return std::chrono::duration_cast<std::chrono::seconds>(m_waited_time)
        .count();
  }

  // The number of threads may be set at most once to a positive number
  void set_num_threads(size_t num_threads) {
    always_assert(m_threads == 0);
    always_assert(!is_shut_down());
    if (num_threads == 0) {
      return;
    }
    m_queues = std::make_unique<Queue[]>(num_threads);
    m_threads = num_threads;
    {
      std::unique_lock<std::mutex> lock{m_mutex};
      m_running = num_threads;
    }

    start_workers(num_threads);
  }

  // Post a work item with a priority. This method is thread safe. Once it has
  // counted its work item, it is done with the pool before `wait` can see that
  // work item finished. A caller on another thread that may still be about to
  // post must keep the pool alive until that call returns; work items and the
  // thread that calls `join` need no such care.
  void post(int priority, std::function<void()> f) {
    always_assert(m_threads > 0);
    // A post that already sees the pool shut down fails without changing its
    // state, so that rejected posts cannot keep a closed pool from finishing.
    always_assert_log(!is_shut_down(),
                      "Work posted to a pool that is shut down");
    // Either the pool was shut down before this step and the post fails, or
    // the workers keep running until this work item has finished. A
    // `join(false)` that begins meanwhile still rejects later posts, including
    // posts by this work item. Only a post that started before the shutdown
    // can count and then take its count back.
    const size_t previous_state = m_state.fetch_add(1);
    if ((previous_state & kShutDown) != 0) {
      finish_dropped_work_item();
      always_assert_log(false, "Work posted to a pool that is shut down");
    }
    size_t index = s_worker_queue;
    if (s_worker_pool != this) {
      const size_t ticket =
          m_next_queue.fetch_add(1, std::memory_order_relaxed);
      index = ticket % m_threads;
    }
    auto& queue = m_queues[index];
    std::unique_lock<std::mutex> lock{queue.mutex, std::defer_lock};
    WorkItem item;
    try {
      item = std::make_unique<std::function<void()>>(std::move(f));
      // The move may have left a live copy in `f`; see `WorkItem`.
      f = nullptr;
      lock.lock();
      insert(queue, priority, std::move(item));
    } catch (...) {
      if (lock.owns_lock()) {
        lock.unlock();
      }
      f = nullptr;
      item = nullptr;
      finish_dropped_work_item();
      throw;
    }
    queue.size.fetch_add(1, std::memory_order_relaxed);
    m_pending_work_items.fetch_add(1);
    // This thread counts the work item before it checks for idle threads, and
    // an idle thread counts itself before it checks for work. So either this
    // thread sees the idle thread and wakes it, or the idle thread sees the
    // work item and does not sleep. This happens under the queue lock, so that
    // no worker can take and finish the work item before this thread has
    // checked for idle threads. A thread that is not a worker must still keep
    // the pool alive until `post` returns.
    if (m_idle.load() > 0) {
      std::lock_guard<std::mutex> idle_lock{m_mutex};
      m_work_condition.notify_one();
    }
  }

  // Wait for all work items to be processed.
  void wait(bool init_shutdown = false) {
    always_assert(m_threads > 0);
    auto start = std::chrono::steady_clock::now();
    {
      // We wait until *all* work is done, i.e. nothing is running or pending.
      std::unique_lock<std::mutex> lock{m_mutex};
      m_done_condition.wait(lock, [&]() {
        return init_shutdown ? shut_down_if_done()
                             : unfinished(m_state.load()) == 0;
      });
    }
    auto end = std::chrono::steady_clock::now();
    m_waited_time += end - start;
  }

  void join(bool allow_new_work = true) {
    always_assert(m_threads > 0);
    always_assert(!is_shut_down());
    if (!allow_new_work) {
      // Under m_mutex, so that no worker decides to wait for work between
      // checking for shutdown and waiting.
      std::unique_lock<std::mutex> lock{m_mutex};
      m_state.fetch_or(kShutDown);
      m_work_condition.notify_all();
    }
    wait(/*init_shutdown=*/allow_new_work);
    {
      std::unique_lock<std::mutex> lock{m_mutex};
      m_not_running_condition.wait(lock, [this] { return m_running == 0; });
    }
    for (auto& thread : m_pool) {
      thread.join();
    }
    m_pool = decltype(m_pool)();
  }

 private:
  static size_t unfinished(size_t state) { return state & ~kShutDown; }

  bool is_shut_down() const { return (m_state.load() & kShutDown) != 0; }

  // Shuts the pool down if nothing is unfinished, in the same atomic step as
  // the check, so that no `post` can count a work item in between; returns
  // whether the pool is shut down with all work done. Must be called with
  // m_mutex held, so that no worker decides to wait for work between checking
  // for shutdown and waiting.
  bool shut_down_if_done() {
    size_t state = 0;
    const bool shut_down = m_state.compare_exchange_strong(state, kShutDown);
    if (shut_down) {
      m_work_condition.notify_all();
      return true;
    }
    return state == kShutDown;
  }

  // Workers stop once the pool is shut down and all work is done.
  bool stopping() const { return m_state.load() == kShutDown; }

  // Uncounts a work item. The last one to finish wakes `wait`, and, if the
  // pool is shut down, the workers, so that they stop.
  void finish_work_item() {
    const size_t previous_state = m_state.fetch_sub(1);
    if (unfinished(previous_state) == 1) {
      std::lock_guard<std::mutex> lock{m_mutex};
      notify_done();
    }
  }

  // Like `finish_work_item`, for a work item that `post` drops. The poster need
  // not be a worker, whose `run` the pool waits for, so it uncounts under
  // m_mutex: if its count came before `join` saw no unfinished work, `wait`
  // cannot see the count reach zero, and `join` cannot return, before this
  // thread is done with the pool. A later post is the caller's to prevent, as
  // `post` says.
  void finish_dropped_work_item() {
    std::lock_guard<std::mutex> lock{m_mutex};
    const size_t previous_state = m_state.fetch_sub(1);
    if (unfinished(previous_state) == 1) {
      notify_done();
    }
  }

  // Must be called with m_mutex held.
  void notify_done() {
    m_done_condition.notify_all();
    if (is_shut_down()) {
      m_work_condition.notify_all();
    }
  }

  // If it throws, it leaves the queue unchanged, so that no empty priority
  // bucket is left for `take` to pick, and leaves `item` with the caller, so
  // that it is never destroyed while the queue lock is held.
  static void insert(Queue& queue, int priority, WorkItem&& item) {
    auto [it, inserted] = queue.work_items.try_emplace(priority);
    try {
      it->second.push(std::move(item));
    } catch (...) {
      if (inserted) {
        queue.work_items.erase(it);
      }
      throw;
    }
  }

  // Takes the highest-priority work item of the first non-empty queue,
  // starting with the thread's own queue; returns nullptr once the pool is
  // shut down and all work is done.
  WorkItem take(size_t own_queue) {
    for (;;) {
      if (m_pending_work_items.load() > 0) {
        for (size_t i = 0; i < m_threads; ++i) {
          auto& queue = m_queues[(own_queue + i) % m_threads];
          if (queue.size.load(std::memory_order_relaxed) == 0) {
            continue;
          }
          std::unique_lock<std::mutex> lock{queue.mutex};
          if (queue.work_items.empty()) {
            continue;
          }
          queue.size.fetch_sub(1, std::memory_order_relaxed);
          m_pending_work_items.fetch_sub(1);
          // Find work item with highest priority
          auto p_it = std::prev(queue.work_items.end());
          auto& items = p_it->second;
          auto f = std::move(items.front());
          items.pop();
          if (items.empty()) {
            queue.work_items.erase(p_it);
          }
          return f;
        }
        // Another thread took the work item we saw counted.
        continue;
      }
      // Wait for work or for the workers to stop.
      std::unique_lock<std::mutex> lock{m_mutex};
      m_idle.fetch_add(1);
      m_work_condition.wait(lock, [&]() {
        return m_pending_work_items.load() != 0 || stopping();
      });
      m_idle.fetch_sub(1);
      if (stopping()) {
        return nullptr;
      }
    }
  }

  void run(size_t own_queue) {
    s_worker_pool = this;
    s_worker_queue = own_queue;
    auto not_running = [&]() {
      s_worker_pool = nullptr;
      std::unique_lock<std::mutex> lock{m_mutex};
      if (--m_running == 0) {
        m_not_running_condition.notify_one();
      }
    };

    for (;;) {
      auto f = take(own_queue);
      if (!f) {
        not_running();
        return;
      }

      run_work_item(*f);
      // Destroying the work item may post more work, which must be counted
      // before this work item is uncounted.
      f = nullptr;
      finish_work_item();
    }
  }

  // Workers that have started use this pool until it is joined, so failing to
  // start one more must not let the constructor unwind and destroy the pool.
  void start_workers(size_t num_threads) noexcept {
    try {
      sparta::AsyncRunner* async_runner =
          redex_thread_pool::ThreadPool::get_instance();
      if (async_runner != nullptr) {
        for (size_t i = 0; i < num_threads; ++i) {
          async_runner->run_async([this, i]() { this->run(i); });
        }
        return;
      }

      boost::thread::attributes attrs;
      attrs.set_stack_size(static_cast<size_t>(8 * 1024 * 1024)); // 8MB stack.

      for (size_t i = 0; i < num_threads; ++i) {
        m_pool.emplace_back(attrs, [this, i]() { this->run(i); });
      }
    } catch (std::exception& e) {
      redex_workqueue_impl::redex_queue_exception_handler(e);
      std::terminate();
    }
  }

  // A redex_thread_pool::ThreadPool would store an exception that escapes a
  // worker for its own join and leave the item counted as unfinished, so
  // `wait` and `join` would never return. Exceptions that do not derive from
  // std::exception leave this noexcept function too and terminate just the
  // same.
  static void run_work_item(const std::function<void()>& f) noexcept {
    try {
      f();
    } catch (std::exception& e) {
      redex_workqueue_impl::redex_queue_exception_handler(e);
      std::terminate();
    }
  }
};
