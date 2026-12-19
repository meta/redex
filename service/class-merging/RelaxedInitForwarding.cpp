/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "RelaxedInitForwarding.h"

#include <algorithm>

#include "ClassAssemblingUtils.h"
#include "ConcurrentContainers.h"
#include "ConfigFiles.h"
#include "ConstructorAnalysis.h"
#include "ControlFlow.h"
#include "Debug.h"
#include "IRCode.h"
#include "MethodProfiles.h"
#include "Model.h"
#include "ModelStats.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "SourceBlocksUtils.h"
#include "Walkers.h"

namespace class_merging {

RelaxedInitForwarding::RelaxedInitForwarding(
    const Scope& scope,
    const Mergeability& mergeability,
    UnorderedSet<const DexMethod*>* hot_methods)
    : m_exclusions(mergeability.relaxed_init_exclusions) {
  const auto& relaxed_inits = mergeability.relaxed_inits;
  if (relaxed_inits.empty()) {
    return;
  }
  const auto is_hot = [&](const DexMethod* method) {
    return hot_methods->find(method) != hot_methods->end();
  };
  // The forwarding constructor for each super-type constructor, by type.
  UnorderedMap<const DexType*, UnorderedMap<const DexMethod*, DexMethod*>>
      ctors_by_type;
  m_forwarders.reserve(relaxed_inits.size());
  for (const auto& [type, inits] : relaxed_inits) {
    auto& forwarders =
        m_forwarders.emplace_back(type, std::vector<Forwarder>()).second;
    auto& ctors = ctors_by_type[type];
    const bool hot =
        std::any_of(inits.callers.begin(), inits.callers.end(), is_hot);
    for (const auto& forwarder : inits.forwarders) {
      auto* ctor = forwarder.existing_ctor;
      const bool created = ctor == nullptr;
      if (created) {
        ctor = create_forwarding_ctor(const_cast<DexType*>(type),
                                      forwarder.super_ctor);
        type_class(type)->add_method(ctor);
      }
      if (hot) {
        hot_methods->insert(ctor);
      }
      ctors.emplace(forwarder.super_ctor, ctor);
      forwarders.push_back(Forwarder{forwarder.super_ctor, ctor, created, {}});
    }
  }

  ConcurrentMap<const DexMethod*, std::vector<Site>> sites_by_ctor;
  walk::parallel::code(scope, [&](DexMethod* method, IRCode& code) {
    auto found = constructor_analysis::find_relaxed_inits(
        method,
        [&](const DexType* type) { return ctors_by_type.count(type) != 0u; });
    if (found.empty()) {
      return;
    }
    UnorderedMap<const IRInstruction*, DexMethod*> invoke_to_ctor;
    for (const auto& relaxed_init : found) {
      const auto& ctors =
          ctors_by_type.at(relaxed_init.new_instance->get_type());
      auto it = ctors.find(relaxed_init.resolved_init);
      always_assert_log(it != ctors.end(),
                        "No forwarding constructor for %s in %s",
                        SHOW(relaxed_init.invoke), SHOW(method));
      auto [invoke_it, emplaced] =
          invoke_to_ctor.emplace(relaxed_init.invoke, it->second);
      always_assert_log(emplaced || invoke_it->second == it->second,
                        "%s initializes different types in %s",
                        SHOW(relaxed_init.invoke), SHOW(method));
    }
    auto iterable = cfg::InstructionIterable(code.cfg());
    for (auto it = iterable.begin(); it != iterable.end(); ++it) {
      auto ctor_it = invoke_to_ctor.find(it->insn);
      if (ctor_it == invoke_to_ctor.end()) {
        continue;
      }
      auto* ctor = ctor_it->second;
      it->insn->set_method(ctor);
      Site site{
          method, it->insn,
          source_blocks::get_last_source_block_before(it.block(), it.unwrap())};
      sites_by_ctor.update(ctor, [&](const DexMethod*, std::vector<Site>& sites,
                                     bool) { sites.push_back(site); });
    }
  });

  for (auto& [type, forwarders] : m_forwarders) {
    for (auto& forwarder : forwarders) {
      auto* sites = sites_by_ctor.get_unsafe(forwarder.ctor);
      if (sites == nullptr) {
        continue;
      }
      forwarder.sites = std::move(*sites);
      // Each caller adds its sites at once, in code order.
      std::stable_sort(forwarder.sites.begin(), forwarder.sites.end(),
                       [](const Site& a, const Site& b) {
                         return compare_dexmethods(a.caller, b.caller);
                       });
    }
  }
}

void RelaxedInitForwarding::keep_merged(const Model& model,
                                        ConfigFiles& conf,
                                        bool update_method_profiles_stats,
                                        ModelStats* stats) {
  stats->m_relaxed_init_exclusions += m_exclusions;
  // A type with relaxed inits is only a merging target of a model that
  // generates type tags (see RelaxedInitExclusions), and ModelMerger merges
  // every merger of such a model.
  TypeSet merged;
  model.walk_hierarchy([&](const MergerType& merger) {
    merged.insert(merger.mergeables.begin(), merger.mergeables.end());
  });
  auto& method_profiles = conf.get_method_profiles();
  for (const auto& [type, forwarders] : m_forwarders) {
    if (merged.count(type) == 0u) {
      revert(type, forwarders);
      continue;
    }
    for (const auto& forwarder : forwarders) {
      stats->m_relaxed_init_sites_rewritten += forwarder.sites.size();
      if (!forwarder.created) {
        ++stats->m_relaxed_init_ctors_reused;
        continue;
      }
      ++stats->m_relaxed_init_ctors_created;
      if (forwarder.sites.empty()) {
        continue;
      }
      std::vector<SourceBlock*> source_blocks;
      std::vector<DexMethod*> callers;
      for (const auto& site : forwarder.sites) {
        if (site.source_block != nullptr) {
          source_blocks.push_back(site.source_block);
        }
        if (callers.empty() || callers.back() != site.caller) {
          callers.push_back(site.caller);
        }
      }
      source_blocks::insert_source_blocks_summing_call_sites(forwarder.ctor,
                                                             source_blocks);
      if (update_method_profiles_stats) {
        method_profiles.derive_stats(forwarder.ctor, callers);
      }
    }
  }
  m_forwarders.clear();
}

void RelaxedInitForwarding::revert_all(Model* model) {
  UnorderedSet<const DexMethod*> created;
  for (const auto& [type, forwarders] : m_forwarders) {
    for (const auto& forwarder : forwarders) {
      if (forwarder.created) {
        created.insert(forwarder.ctor);
      }
    }
  }
  model->remove_dmethods(created);
  for (const auto& [type, forwarders] : m_forwarders) {
    revert(type, forwarders);
  }
  m_forwarders.clear();
}

void RelaxedInitForwarding::revert(const DexType* type,
                                   const std::vector<Forwarder>& forwarders) {
  for (const auto& forwarder : forwarders) {
    for (const auto& site : forwarder.sites) {
      site.invoke->set_method(forwarder.super_ctor);
    }
    if (forwarder.created) {
      type_class(type)->remove_method(forwarder.ctor);
      DexMethod::delete_method(forwarder.ctor);
    }
  }
}

} // namespace class_merging
