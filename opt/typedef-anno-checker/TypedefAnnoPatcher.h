/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ConcurrentContainers.h"
#include "LiveRange.h"
#include "MethodOverrideGraph.h"
#include "Pass.h"
#include "TypeInference.h"
#include "TypedefAnnoCheckerPass.h"

namespace typedef_anno {
bool is_not_str_nor_int(const type_inference::TypeEnvironment& env, reg_t reg);

bool has_typedef_annos(const ParamAnnotations* param_annos,
                       const UnorderedSet<const DexType*>& typedef_annos);
} // namespace typedef_anno

using TypedefAnnoType = DexType;

struct Stats {
  size_t num_patched_parameters{0};
  size_t num_patched_fields_and_methods{0};
  Stats() = default;

  Stats& operator+=(const Stats& other) {
    num_patched_parameters += other.num_patched_parameters;
    num_patched_fields_and_methods += other.num_patched_fields_and_methods;
    return *this;
  }

  bool not_zero() const {
    return num_patched_parameters != 0 || num_patched_fields_and_methods != 0;
  }
};

struct ParamCandidate {
  DexMethod* method;
  src_index_t index;

  ParamCandidate(DexMethod* method, src_index_t src_index)
      : method(method), index(src_index) {}
};

inline size_t hash_value(ParamCandidate pc) {
  return (reinterpret_cast<size_t>(pc.method)) ^ static_cast<size_t>(pc.index);
}

inline bool operator==(const ParamCandidate& a, const ParamCandidate& b) {
  return a.method == b.method && a.index == b.index;
}

inline bool compare_param_candidate(const ParamCandidate& l,
                                    const ParamCandidate& r) {
  if (l.method == r.method) {
    return l.index < r.index;
  }
  return compare_dexmethods(l.method, r.method);
}

class PatchingCandidates {

 public:
  void add_field_candidate(DexField* field, const TypedefAnnoType* anno) {
    add_candidate(m_field_candidates, field, anno);
  }
  void add_method_candidate(DexMethod* method, const TypedefAnnoType* anno) {
    add_candidate(m_method_candidates, method, anno);
  }
  void add_param_candidate(DexMethod* method,
                           const TypedefAnnoType* anno,
                           src_index_t index) {
    add_candidate(m_param_candidates, ParamCandidate(method, index), anno);
  }
  size_t candidates_size() const {
    return m_field_candidates.size() + m_method_candidates.size() +
           m_param_candidates.size();
  }
  void apply_patching(Stats& class_stats);

 private:
  // A member inferred to carry two different typedefs gets neither: its value
  // reaches sinks of both typedefs, so the checker reports it at those sinks.
  // nullptr marks such a member.
  template <typename Map, typename Key>
  static void add_candidate(Map& candidates,
                            Key key,
                            const TypedefAnnoType* anno) {
    candidates.update(
        std::move(key),
        [anno](const auto&, const TypedefAnnoType*& stored, bool exists) {
          if (!exists) {
            stored = anno;
          } else if (stored != anno) {
            stored = nullptr;
          }
        });
  }

  ConcurrentMap<DexField*, const TypedefAnnoType*> m_field_candidates;
  ConcurrentMap<DexMethod*, const TypedefAnnoType*> m_method_candidates;
  ConcurrentMap<ParamCandidate,
                const TypedefAnnoType*,
                boost::hash<ParamCandidate>>
      m_param_candidates;
};

class TypedefAnnoPatcher {
 public:
  explicit TypedefAnnoPatcher(
      const TypedefAnnoCheckerPass::Config& config,
      const method_override_graph::Graph& method_override_graph)
      : m_method_override_graph(method_override_graph),
        m_max_iteration(config.max_patcher_iteration) {
    m_typedef_annos.insert(config.int_typedef);
    m_typedef_annos.insert(config.str_typedef);
  }

  void run(const Scope& scope);

  void print_stats(PassManager& mgr);

 private:
  void collect_overriding_method_candidates(DexMethod* m,
                                            PatchingCandidates& candidates);

  void patch_synth_cls_fields_from_ctor_param(DexMethod* ctor,
                                              Stats& class_stats);

  void fix_kt_enum_ctor_param(const DexClass* cls, Stats& class_stats);

  UnorderedSet<const TypedefAnnoType*> m_typedef_annos;
  const method_override_graph::Graph& m_method_override_graph;
  const size_t m_max_iteration;

  Stats m_patcher_stats;
};
