/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexStore.h"
#include "IODIPlan.h"

// Bookkeeping for IODI (instruction offset debug information): a stack trace
// line holds an instruction offset rather than a source line. Methods can
// share a debug program that advances the line with the pc; when the layer
// mode does not require one (IODILayerMode), layer 0 emits none and relies on
// the runtime printing the pc. Higher layers encode the layer in the line's
// high bits (DexOutput::kIODILayerShift), and the stack trace name
// (com.foo.Bar.method) together with the layer identifies the method, since
// overloads share the name:
//
// - mark_methods() groups each class's methods by stack trace name. A name
//   shared by several methods forms a cluster with a canonical member
//   (get_canonical_method, is_in_global_cluster). A cluster with more members
//   than IODI layers (one without layers) is too large
//   (get_too_large_cluster_canonical_methods): its methods cannot use IODI.
// - IODI emission skips methods with no debug item or no instructions. Of the
//   rest, those in a too-large cluster or excluded by the size plan
//   (iodi::plan_programs), unless they share a sparse program
//   (share_sparse_programs), are marked huge (mark_method_huge, is_huge) and
//   get normal debug info; a method that uses IODI records its layer
//   (set_iodi_layer). Use has_iodi_layer, not !is_huge, to find the methods
//   that use IODI.
// - write() writes the stack trace name of each method that uses IODI, with
//   "@<layer>" appended for layers above 0, and its method id.
class IODIMetadata {
 public:
  uint32_t min_sdk{0};

  enum class IODILayerMode : uint8_t {
    // Write all IODI programs.
    kFull,
    // For API level 26 and above, ART defaults to printing PCs
    // in place of line numbers so IODI debug programs aren't needed.
    kSkipLayer0AtApi26,
    // Always skip the layer 0 programs except for primary. Mostly for testing.
    kAlwaysSkipLayer0ExceptPrimary,
    // Always skip the layer 0 programs. Mostly for testing.
    kAlwaysSkipLayer0,
  };
  IODILayerMode layer_mode{IODILayerMode::kFull};

  // Prices a byte of an IODI program against a byte of normal debug info when
  // the debug program plan (iodi::plan_programs) picks which methods use IODI.
  double program_byte_weight{iodi::kDefaultProgramByteWeight};

  // Lets methods the debug program plan leaves out share sparse IODI programs
  // (an entry at each offset where a user's position starts, rather than at
  // every offset) instead of each keeping normal debug info.
  bool share_sparse_programs{false};

  static IODILayerMode parseLayerMode(const std::string& v);

  // We can initialize this guy for free. If this feature is enabled then
  // invoke the methods below.
  IODIMetadata() {}

  // Android builds with min_sdk >= 26 don't need IODI to emit debug info
  explicit IODIMetadata(
      uint32_t min_sdk,
      IODILayerMode layer_mode = IODILayerMode::kFull,
      double program_byte_weight = iodi::kDefaultProgramByteWeight,
      bool share_sparse_programs = false)
      : min_sdk{min_sdk},
        layer_mode{layer_mode},
        program_byte_weight{program_byte_weight},
        share_sparse_programs{share_sparse_programs} {}

  // This fills the internal map of stack trace name -> method. This must be
  // called after the last pass and before anything starts to get lowered.
  void mark_methods(DexStoresVector& scope, bool iodi_layers);

  // Called while DexOutput emits debug info: `method` does not use IODI and
  // gets its normal debug info, because its overload cluster is too large or
  // the debug program plan (iodi::plan_programs) left it out. Despite the
  // name, the method itself need not be big.
  void mark_method_huge(const DexMethod* method);

  bool is_huge(const DexMethod* m) const {
    return m_huge_methods.count(m) != 0;
  }

  // Write to disk, pretty usual. Does nothing if filename len is 0.
  using MethodToIdMap = UnorderedMap<DexMethod*, uint64_t>;
  void write(const std::string& iodi_metadata_filename,
             const MethodToIdMap& method_to_id);

  // Write to out. Underlying logic used by write(const std::string&, ...)
  // but exposed for testing.
  void write(std::ostream& ofs, const MethodToIdMap& method_to_id);

  static std::string get_iodi_name(const DexMethod* m);
  static std::string get_layered_name(std::string base_name, size_t layer);

  const DexMethod* get_canonical_method(const DexMethod* m) const {
    auto it = m_canonical.find(m);
    if (it == m_canonical.end()) {
      return m;
    }

    return it->second;
  }

  const UnorderedSet<const DexMethod*>&
  get_too_large_cluster_canonical_methods() const {
    return m_too_large_cluster_canonical_methods;
  }

  bool is_in_global_cluster(const DexMethod* m) const {
    return m_canonical.find(m) != m_canonical.end();
  }

  void set_iodi_layer(const DexMethod* method, size_t layer);
  size_t get_iodi_layer(const DexMethod* method) const;
  bool has_iodi_layer(const DexMethod* method) const;

 private:
  UnorderedSet<const DexMethod*> m_too_large_cluster_canonical_methods;
  UnorderedMap<const DexMethod*, const DexMethod*> m_canonical;

  UnorderedMap<const DexMethod*, size_t> m_iodi_method_layers;

  // Methods given normal debug info during IODI emission; see
  // mark_method_huge.
  UnorderedSet<const DexMethod*> m_huge_methods;

  bool m_marked{false};
};
