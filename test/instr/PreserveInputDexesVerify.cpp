/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <cstdlib>
#include <filesystem>
#include <gtest/gtest.h>

#include "RedexTestUtils.h"

// A run with `preserve_input_dexes` keeps the input dex, although its config
// runs passes that change code.
TEST(PreserveInputDexes, KeepsTheInputDex) {
  const char* pre = std::getenv("dex_pre");
  const char* post = std::getenv("dex_post");
  ASSERT_NE(pre, nullptr);
  ASSERT_NE(post, nullptr);
  EXPECT_GT(std::filesystem::file_size(pre), 0);
  EXPECT_TRUE(redex::are_files_equal(pre, post));
}
