/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <utility>
#include <vector>

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "MergeabilityCheck.h"
#include "RelaxedInits.h"

class IRInstruction;
struct ConfigFiles;
struct SourceBlock;

namespace class_merging {

class Model;
struct ModelStats;

/**
 * Relaxed init inlining leaves `new-instance A; invoke-direct S.<init>`, with S
 * a super type of A, and can delete all of A's constructors. To merge A, class
 * merging gives it a forwarding constructor `A.<init>(P) { S.<init>(this, P);
 * }` for each such S.<init>(P) and points the relaxed inits at them (see
 * RelaxedInits). Building the model and merging then treat A like any other
 * class.
 *
 * The class merging service forwards the relaxed inits of a model's merging
 * targets before it builds the model. Once the model is built, it keeps the
 * forwarding of the types the model merges and reverts the rest, so that a type
 * that is not merged keeps its relaxed inits. Only building the model may run
 * in between, as reverting rewrites the recorded constructor calls.
 */
class RelaxedInitForwarding {
 public:
  /**
   * Gives each type in `mergeability.relaxed_inits` its forwarding
   * constructors, creating the ones it lacks, and points its relaxed inits at
   * them. A type's forwarding constructors join `hot_methods` when one of its
   * relaxed inits is in a method of `hot_methods`, as the inlined constructor
   * body runs there. Relies on L15: a forwarding constructor may call a
   * constructor of any superclass.
   */
  RelaxedInitForwarding(const Scope& scope,
                        const Mergeability& mergeability,
                        UnorderedSet<const DexMethod*>* hot_methods);

  /**
   * Reverts the forwarding of the types that `model` does not merge. Each
   * created forwarding constructor that stays gets the source blocks of its
   * call sites, summed, and, if `update_method_profiles_stats`, method profile
   * stats derived from its callers. Adds the relaxed-init counts to `stats`.
   */
  void keep_merged(const Model& model,
                   ConfigFiles& conf,
                   bool update_method_profiles_stats,
                   ModelStats* stats);

  /**
   * Reverts all of the forwarding, and removes the forwarding constructors it
   * deletes from the direct methods of `model`'s mergers, which list them when
   * `model` was built after this forwarding.
   */
  void revert_all(Model* model);

 private:
  struct Site {
    DexMethod* caller;
    IRInstruction* invoke;
    SourceBlock* source_block;
  };

  struct Forwarder {
    DexMethod* super_ctor;
    DexMethod* ctor;
    bool created;
    // The rewritten constructor calls, by caller, in code order.
    std::vector<Site> sites;
  };

  static void revert(const DexType* type,
                     const std::vector<Forwarder>& forwarders);

  RelaxedInitExclusions m_exclusions;
  // The forwarding constructors of each type, in type order.
  std::vector<std::pair<const DexType*, std::vector<Forwarder>>> m_forwarders;
};

} // namespace class_merging
