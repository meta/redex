/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ThreadPool.h"

#include <cstdlib>
#include <exception>
#include <gtest/gtest.h>
#include <stdexcept>
#include <string_view>

#include "PriorityThreadPool.h"

// While a redex_thread_pool::ThreadPool exists, every WorkQueue and
// PriorityThreadPool runs its workers on the pool's threads.
class RedexThreadPoolTest : public ::testing::Test {
 protected:
  void SetUp() override { redex_thread_pool::ThreadPool::create(); }
  void TearDown() override { redex_thread_pool::ThreadPool::destroy(); }
};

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
