/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <boost/filesystem/operations.hpp>
#include <boost/filesystem/path.hpp>

#include <fstream>
#include <map>
#include <string>
#include <vector>

class DexClass;

namespace redex {

using namespace boost::filesystem;

struct TempDir {
  TempDir() = default;
  explicit TempDir(std::string path) : path(std::move(path)), released(false) {}
  TempDir(const TempDir& other) = delete;
  TempDir(TempDir&& other) noexcept
      : path(std::move(other.path)), released{other.released} {
    other.released = true;
  }

  ~TempDir() {
    if (!released) {
      remove_all(path);
    }
  }

  TempDir& operator=(const TempDir& rhs) = delete;
  TempDir& operator=(TempDir&& rhs) noexcept {
    path = std::move(rhs.path);
    released = rhs.released;
    rhs.released = true;
    return *this;
  }

  void release() { released = true; }

  std::string path;
  bool released{true};
};

inline TempDir make_tmp_dir(const char* boost_template_str) {
  auto path = temp_directory_path();
  path += path::preferred_separator;
  path += unique_path(boost_template_str);
  create_directories(path);
  return TempDir(path.string());
}

inline void copy_file(const std::string& from, const std::string& to) {
  std::ifstream src_stream(from, std::ios::binary);
  std::ofstream dest_stream(to, std::ios::binary);
  dest_stream << src_stream.rdbuf();
}

// Writes `lines`, each followed by a newline, to the file `name` in `dir`, and
// returns its path.
inline std::string write_lines(const std::string& dir,
                               const std::string& name,
                               const std::vector<std::string>& lines) {
  std::string path = dir + "/" + name;
  std::ofstream out(path);
  for (const auto& line : lines) {
    out << line << "\n";
  }
  return path;
}

bool are_files_equal(const std::string&, const std::string&);

// Prints the instructions of every method with code, keyed by the method, so
// that code read into different RedexContexts can be compared. The code must
// not have its CFG built.
std::map<std::string, std::vector<std::string>> show_instructions_by_method(
    const std::vector<DexClass*>& classes);
} // namespace redex
