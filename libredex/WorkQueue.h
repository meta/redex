/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <algorithm>
#include <cstddef>
#include <exception>
#include <optional>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

#include <sparta/WorkQueue.h>

#include "DeterministicContainers.h"
#include "Thread.h"
#include "ThreadPool.h"

namespace redex_workqueue_impl {

void redex_queue_exception_handler(std::exception& e);

// Helper classes so the type of Executor can be inferred
template <typename Input, typename Fn>
struct NoStateWorkQueueHelper {
  Fn fn;
  void operator()(sparta::WorkerState<Input>*, Input a) {
    try {
      fn(std::move(a));
    } catch (std::exception& e) {
      redex_queue_exception_handler(e);
      throw;
    }
  }
};

template <typename Input, typename Fn>
struct WithStateWorkQueueHelper {
  Fn fn;
  void operator()(sparta::WorkerState<Input>* state, Input a) {
    try {
      fn(state, std::move(a));
    } catch (std::exception& e) {
      redex_queue_exception_handler(e);
      throw;
    }
  }
};

} // namespace redex_workqueue_impl

namespace redex_parallel::impl {
constexpr size_t default_num_threads(size_t affinity_concurrency,
                                     size_t hardware_concurrency) {
  const auto available_concurrency =
      affinity_concurrency != 0 ? affinity_concurrency : hardware_concurrency;
  return std::max<size_t>(1, available_concurrency);
}
std::optional<size_t> parse_max_threads(std::string_view value);
} // namespace redex_parallel::impl

namespace redex_parallel {
size_t default_num_threads();

// The default `Reduce` of `workqueue_reduce`: adds `addend` to `*accumulator`.
template <class T>
struct plus_assign {
  void operator()(const T& addend, T* accumulator) const {
    *accumulator += addend;
  }
};
} // namespace redex_parallel

/**
 * A wrapper around a type which allocates it aligned to the cache line.
 * This avoids potential cache line bouncing as different cores issue
 * concurrent writes to distinct instances of \p T that would otherwise have
 * occupied the same line.
 */
template <typename T>
class CacheAligned {
 public:
  template <typename... Args>
  // NOLINTNEXTLINE(google-explicit-constructor,hicpp-explicit-conversions)
  CacheAligned(Args&&... args) : m_aligned(std::forward<Args>(args)...) {}

  // NOLINTNEXTLINE(google-explicit-constructor,hicpp-explicit-conversions)
  inline operator T&();

 private:
  alignas(CACHE_LINE_SIZE) T m_aligned;
};

template <typename T>
inline CacheAligned<T>::operator T&() {
  // TODO: Restore assertion.
  // struct Canary {
  //   int x;
  //   CacheAligned<T> aligned;
  // };
  // static_assert(offsetof(Canary, aligned) % CACHE_LINE_SIZE == 0,
  //              "Expecting alignment to cache line size.");

  return m_aligned;
}

// These functions are the most convenient way to create a sparta::WorkQueue
template <class Input,
          typename Fn,
          typename std::enable_if<sparta::Arity<Fn>::value == 1, int>::type = 0>
sparta::WorkQueue<Input,
                  redex_workqueue_impl::NoStateWorkQueueHelper<Input, Fn>>
workqueue_foreach(const Fn& fn,
                  size_t num_threads = redex_parallel::default_num_threads(),
                  bool push_tasks_while_running = false) {
  return sparta::WorkQueue<
      Input, redex_workqueue_impl::NoStateWorkQueueHelper<Input, Fn>>(
      redex_workqueue_impl::NoStateWorkQueueHelper<Input, Fn>{fn}, num_threads,
      push_tasks_while_running, redex_thread_pool::ThreadPool::get_instance());
}
template <class Input,
          typename Fn,
          typename std::enable_if<sparta::Arity<Fn>::value == 2, int>::type = 0>
sparta::WorkQueue<Input,
                  redex_workqueue_impl::WithStateWorkQueueHelper<Input, Fn>>
workqueue_foreach(const Fn& fn,
                  size_t num_threads = redex_parallel::default_num_threads(),
                  bool push_tasks_while_running = false) {
  return sparta::WorkQueue<
      Input, redex_workqueue_impl::WithStateWorkQueueHelper<Input, Fn>>(
      redex_workqueue_impl::WithStateWorkQueueHelper<Input, Fn>{fn},
      num_threads, push_tasks_while_running,
      redex_thread_pool::ThreadPool::get_instance());
}

template <class Input,
          typename Fn,
          typename Items,
          typename std::enable_if<sparta::Arity<Fn>::value == 1, int>::type = 0>
void workqueue_run(const Fn& fn,
                   Items& items,
                   size_t num_threads = redex_parallel::default_num_threads(),
                   bool push_tasks_while_running = false) {
  auto wq = sparta::WorkQueue<
      Input, redex_workqueue_impl::NoStateWorkQueueHelper<Input, Fn>>(
      redex_workqueue_impl::NoStateWorkQueueHelper<Input, Fn>{fn}, num_threads,
      push_tasks_while_running, redex_thread_pool::ThreadPool::get_instance());
  for (Input item : UnorderedIterable(items)) {
    wq.add_item(std::move(item));
  }
  wq.run_all();
}
template <class Input,
          typename Fn,
          typename Items,
          typename std::enable_if<sparta::Arity<Fn>::value == 1, int>::type = 0>
void workqueue_run(const Fn& fn,
                   const Items& items,
                   size_t num_threads = redex_parallel::default_num_threads(),
                   bool push_tasks_while_running = false) {
  auto wq = sparta::WorkQueue<
      Input, redex_workqueue_impl::NoStateWorkQueueHelper<Input, Fn>>(
      redex_workqueue_impl::NoStateWorkQueueHelper<Input, Fn>{fn}, num_threads,
      push_tasks_while_running, redex_thread_pool::ThreadPool::get_instance());
  for (Input item : UnorderedIterable(items)) {
    wq.add_item(std::move(item));
  }
  wq.run_all();
}
template <class Input,
          typename Fn,
          typename Items,
          typename std::enable_if<sparta::Arity<Fn>::value == 2, int>::type = 0>
void workqueue_run(const Fn& fn,
                   Items& items,
                   size_t num_threads = redex_parallel::default_num_threads(),
                   bool push_tasks_while_running = false) {
  auto wq = sparta::WorkQueue<
      Input, redex_workqueue_impl::WithStateWorkQueueHelper<Input, Fn>>(
      redex_workqueue_impl::WithStateWorkQueueHelper<Input, Fn>{fn},
      num_threads, push_tasks_while_running,
      redex_thread_pool::ThreadPool::get_instance());
  for (Input item : UnorderedIterable(items)) {
    wq.add_item(std::move(item));
  }
  wq.run_all();
}
template <class Input,
          typename Fn,
          typename Items,
          typename std::enable_if<sparta::Arity<Fn>::value == 2, int>::type = 0>
void workqueue_run(const Fn& fn,
                   const Items& items,
                   size_t num_threads = redex_parallel::default_num_threads(),
                   bool push_tasks_while_running = false) {
  auto wq = sparta::WorkQueue<
      Input, redex_workqueue_impl::WithStateWorkQueueHelper<Input, Fn>>(
      redex_workqueue_impl::WithStateWorkQueueHelper<Input, Fn>{fn},
      num_threads, push_tasks_while_running,
      redex_thread_pool::ThreadPool::get_instance());
  for (Input item : UnorderedIterable(items)) {
    wq.add_item(std::move(item));
  }
  wq.run_all();
}
template <class InteralType, typename Fn>
void workqueue_run_for(
    InteralType start,
    InteralType end,
    const Fn& fn,
    size_t num_threads = redex_parallel::default_num_threads()) {
  auto wq = sparta::WorkQueue<
      InteralType,
      redex_workqueue_impl::NoStateWorkQueueHelper<InteralType, Fn>>(
      redex_workqueue_impl::NoStateWorkQueueHelper<InteralType, Fn>{fn},
      num_threads,
      /* push_tasks_while_running */ false,
      redex_thread_pool::ThreadPool::get_instance());
  for (InteralType i = start; i < end; i++) {
    wq.add_item(i);
  }
  wq.run_all();
}

/*
 * Computes `n` values in parallel and returns them in index order: makes `n`
 * value-initialized slots, then calls `fill(i, slot)` for each index i in
 * [0, n) with slot i, which no other call touches. On successful return, each
 * index was passed to `fill` exactly once. A slot that `fill` leaves alone
 * keeps its value-initialized value, and the helper never copies or moves a
 * slot. Anything else `fill` updates must be safe to update from several
 * threads at once.
 *
 * `num_threads` must be positive. For nonempty input the helper uses at most
 * `n` workers; for empty input it calls no `fill`. After a `fill` throws, some
 * other fills may still start. Once all workers finish, one of the exceptions
 * is rethrown and the slots are destroyed.
 */
template <class T, typename Fn>
std::vector<T> workqueue_map(
    size_t n,
    const Fn& fill,
    size_t num_threads = redex_parallel::default_num_threads()) {
  static_assert(!std::is_same_v<T, bool>,
                "std::vector<bool> packs its slots into shared words");
  if (n > 0 && n < num_threads) {
    num_threads = n;
  }
  std::vector<T> slots(n);
  workqueue_run_for<size_t>(
      0, n, [&fill, &slots](size_t i) { fill(i, slots[i]); }, num_threads);
  return slots;
}

namespace redex_workqueue_impl {

// Calls `fn(item, acc)` on every item of `items` in parallel, one worker per
// slot of `acc_vec`, where `acc` is the calling worker's own slot.
template <class Input, class Accumulator, typename Items, typename Fn>
void accumulate_per_worker(const Fn& fn,
                           const Items& items,
                           std::vector<CacheAligned<Accumulator>>& acc_vec) {
  workqueue_run<Input>(
      [&fn, &acc_vec](sparta::WorkerState<Input>* state, Input item) {
        Accumulator& acc = acc_vec[state->worker_id()];
        fn(std::move(item), acc);
      },
      items,
      acc_vec.size());
}

// Folds every Accumulator of `acc_vec` into `init` with `reduce`, in order.
template <class Accumulator, class Reduce>
Accumulator fold_accumulators(std::vector<CacheAligned<Accumulator>>& acc_vec,
                              Accumulator init,
                              Reduce& reduce) {
  for (Accumulator& acc : acc_vec) {
    reduce(acc, &init);
  }
  return init;
}

} // namespace redex_workqueue_impl

/*
 * Calls `fn(item, acc)` on every item of `items` in parallel, where `acc` is
 * the calling worker's own Accumulator, so `fn` can update it without a lock.
 * Then default-constructs a `Reduce`, folds every worker's Accumulator into
 * `init` with it, in worker-id order, and returns the result. `num_threads`
 * must be positive.
 *
 * Every worker's Accumulator starts as a copy of `Accumulator()`. `fn` is
 * called from several threads at once. The `Reduce` is constructed only after
 * every `fn` call has returned, on the calling thread, which also runs the
 * fold. `workqueue_reduce_with_reducer` is the variant whose `fn` also gets
 * the `Reduce`.
 *
 * `Reduce` is called as `reduce(addend, &accumulator)`. Three properties make
 * the result independent of the number of threads and of scheduling; none can
 * be expressed as a static_assert:
 *   - `Accumulator()` must be an identity for it, because that is what each
 *     worker's slot starts from and what an idle worker contributes;
 *   - it must be associative and commutative, because work is distributed by a
 *     stealing queue, so which item lands in which slot is not reproducible;
 *   - `fn` must only combine its item's contribution into `acc` with that same
 *     operation (for the default `Reduce`, `acc += contribution`).
 * The slots start from `Accumulator()`, not from `init`: folding them into
 * `init` then adds `init` exactly once, whatever the number of threads.
 */
template <class Input,
          class Accumulator,
          class Reduce = redex_parallel::plus_assign<Accumulator>,
          typename Items,
          typename Fn>
Accumulator workqueue_reduce(
    const Fn& fn,
    const Items& items,
    size_t num_threads = redex_parallel::default_num_threads(),
    Accumulator init = Accumulator()) {
  static_assert(std::is_invocable_v<const Fn&, Input, Accumulator&>,
                "workqueue_reduce calls fn(Input, Accumulator&); a fn that "
                "also takes the Reduce goes to workqueue_reduce_with_reducer");
  std::vector<CacheAligned<Accumulator>> acc_vec(num_threads, Accumulator());
  redex_workqueue_impl::accumulate_per_worker<Input, Accumulator>(fn, items,
                                                                  acc_vec);
  auto reduce = Reduce();
  Accumulator result =
      redex_workqueue_impl::fold_accumulators(acc_vec, std::move(init), reduce);
  return result;
}

/*
 * Like `workqueue_reduce`, but calls `fn(item, acc, reduce)`, where `reduce`
 * is the one `Reduce` instance that afterwards folds the workers'
 * Accumulators, so `fn` can combine its item's contribution into `acc` with
 * the same instance. That instance is default-constructed after every
 * worker's Accumulator exists and before the work, and `fn` calls it from
 * several threads at once. The same three properties apply.
 */
template <class Input,
          class Accumulator,
          class Reduce = redex_parallel::plus_assign<Accumulator>,
          typename Items,
          typename Fn>
Accumulator workqueue_reduce_with_reducer(
    const Fn& fn,
    const Items& items,
    size_t num_threads = redex_parallel::default_num_threads(),
    Accumulator init = Accumulator()) {
  static_assert(std::is_invocable_v<const Fn&, Input, Accumulator&, Reduce&>,
                "workqueue_reduce_with_reducer calls "
                "fn(Input, Accumulator&, Reduce&)");
  std::vector<CacheAligned<Accumulator>> acc_vec(num_threads, Accumulator());
  auto reduce = Reduce();
  redex_workqueue_impl::accumulate_per_worker<Input, Accumulator>(
      [&fn, &reduce](Input item, Accumulator& acc) {
        fn(std::move(item), acc, reduce);
      },
      items,
      acc_vec);
  Accumulator result =
      redex_workqueue_impl::fold_accumulators(acc_vec, std::move(init), reduce);
  return result;
}
