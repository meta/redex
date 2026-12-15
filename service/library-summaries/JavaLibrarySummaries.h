/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <string_view>
#include <vector>

namespace library_summaries {

// The JDK classes whose methods keep every contract summarized for their
// supertypes.
std::vector<std::string_view> java_modeled_classes();

// The text of the summaries of JDK methods, in the format LibrarySummaries.h
// describes.
std::string_view java_library_summaries();

} // namespace library_summaries
