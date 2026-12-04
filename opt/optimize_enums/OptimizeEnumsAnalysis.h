/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <optional>
#include <vector>

#include "ControlFlow.h"
#include "DeterministicContainers.h"
#include "DexClass.h"

namespace optimize_enums {

/**
 * The call through which an enum constructor initializes its instance: its
 * only call to `Enum.<init>(String, int)` or to another constructor of its
 * class, made on the constructor's own `this`.
 */
struct CtorDelegation {
  const DexMethod* ctor;
  IRInstruction* call;
  // `Enum.<init>` or a constructor of the same class.
  const DexMethod* delegate;
  // The parameter of `ctor` that is the only definition of each source of
  // `call`, through any moves, if there is one.
  std::vector<std::optional<ParamIndex>> src_params;
  // The only definition of each source of `call`, through any moves, or null
  // when several or none reach it.
  std::vector<const IRInstruction*> src_defs;
};

enum class CtorAnalysisResult {
  Success,
  CtorNoCode,
  NonUniqueDelegate,
  DelegationCycle,
};

struct EnumCtors {
  CtorAnalysisResult result{CtorAnalysisResult::Success};
  // On success, the delegation of every constructor, each delegate before
  // the constructors that delegate to it.
  std::vector<CtorDelegation> ordered;
};

/**
 * Find how the constructors of `cls` delegate, and order them so that each
 * delegate comes first. Fails when a constructor has no code, does not make
 * exactly one call to `Enum.<init>` or to another constructor of its class,
 * makes that call on an instance other than its own `this` (which only
 * hand-written bytecode does), or when constructors delegate to each other in
 * a cycle, which javac and kotlinc reject as a recursive constructor
 * invocation.
 */
EnumCtors analyze_enum_ctors(const DexClass* cls);

/**
 * Which parameter of each constructor, and of `Enum.<init>`, receives the
 * ordinal, if it is found for every constructor of `ctors`.
 */
std::optional<UnorderedMap<const DexMethod*, uint32_t>> find_ordinal_params(
    const EnumCtors& ctors);

namespace impl {

// Forward declaration.
class Analyzer;

} // namespace impl

class OptimizeEnumsAnalysis final {
 public:
  ~OptimizeEnumsAnalysis();

  explicit OptimizeEnumsAnalysis(
      const DexClass* enum_cls,
      const UnorderedMap<const DexMethod*, uint32_t>& ctor_to_arg_ordinal);

  // Returns true if all candidate enum-field ordinals were determined.
  // Returns false if the analysis had to bail because at least one sfield's
  // value was top at <clinit> exit (in which case any partial entries added
  // to enum_field_to_ordinal for this class are erased before returning).
  bool collect_ordinals(UnorderedMap<DexField*, size_t>& enum_field_to_ordinal);

  // True iff the analysis observed an invoke-direct to one of this enum's
  // constructors whose ordinal argument was not a known constant. This is
  // the most common reason collect_ordinals() returns false; tracked
  // separately so callers can attribute degradation.
  bool had_unknown_ordinal_arg() const;

 private:
  std::unique_ptr<impl::Analyzer> m_analyzer;
  const DexClass* m_cls;
};

} // namespace optimize_enums
