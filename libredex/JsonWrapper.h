/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

#include "DeterministicContainers.h"

namespace Json {
class Value;
} // namespace Json

class JsonWrapper {
 public:
  JsonWrapper();
  explicit JsonWrapper(const Json::Value& config);

  ~JsonWrapper();

  JsonWrapper(JsonWrapper&&) noexcept;
  JsonWrapper& operator=(JsonWrapper&&) noexcept;

  // Typed reads of `name`. The scalar reads (integers, strings, bools and
  // Json::Value) fall back to `dflt` only when `name` is absent: a value
  // that is present and null reads as null, giving 0, "" or a null
  // Json::Value, and a bool read throws std::runtime_error. The container
  // reads (vectors, sets, maps) return `dflt` for an absent or null value,
  // and add an absent `name` as null, which later scalar reads then see.
  // Integer reads go through the 32-bit `asInt()` and `asUInt()`, also for
  // int64_t and size_t, so `dflt` must fit 32 bits too; fractions truncate
  // toward zero. A bool read accepts true/false, 0/1 and, case-insensitively,
  // the strings 0/1, false/true, off/on and no/yes. A value the bool and map
  // reads reject throws std::runtime_error, unless it is an array or object:
  // formatting that for the message is a jsoncpp conversion failure.
  // jsoncpp's conversion failures, such as a string read as an integer or a
  // value outside the 32-bit range, abort or throw Json::LogicError depending
  // on how jsoncpp was built.
  void get(const char* name, int64_t dflt, int64_t& param) const;

  void get(const char* name, size_t dflt, size_t& param) const;

  void get(const char* name, const std::string& dflt, std::string& param) const;

  std::string get(const char* name, const std::string& dflt) const;

  void get(const char* name, bool dflt, bool& param) const;

  bool get(const char* name, bool dflt) const;

  void get(const char* name,
           const std::vector<std::string>& dflt,
           std::vector<std::string>& param) const;

  void get(const char* name,
           const std::vector<std::string>& dflt,
           UnorderedSet<std::string>& param) const;

  void get(const char* name,
           const UnorderedMap<std::string, std::vector<std::string>>& dflt,
           UnorderedMap<std::string, std::vector<std::string>>& param) const;

  void get(const char* name,
           const UnorderedMap<std::string, std::string>& dflt,
           UnorderedMap<std::string, std::string>& param) const;

  void get(const char* name, const Json::Value& dflt, Json::Value& param) const;

  Json::Value get(const char* name, const Json::Value& dflt) const;

  const Json::Value& operator[](const char* name) const;

  bool contains(const char* name) const;

  const Json::Value& unwrap() const { return *m_config; }

 private:
  std::unique_ptr<Json::Value> m_config;
};
