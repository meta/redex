/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ResolveAbsentClassLookups.h"

#include <algorithm>
#include <optional>
#include <string_view>
#include <utility>

#include "CFGMutation.h"
#include "Debug.h"
#include "DexClass.h"
#include "DexUtil.h"
#include "IRInstruction.h"
#include "LiveRange.h"
#include "MethodUtil.h"
#include "SourceBlocks.h"
#include "SourceBlocksUtils.h"
#include "Walkers.h"

namespace {

// What a lookup of a class that cannot be loaded throws.
enum class Failure {
  // From `Class.forName`.
  ClassNotFound,
  // From resolving a type that an instruction names: ART turns the
  // ClassNotFoundException of the lookup into a NoClassDefFoundError.
  NoClassDefFound,
};

std::string_view exception_descriptor(Failure failure) {
  switch (failure) {
  case Failure::ClassNotFound:
    return "Ljava/lang/ClassNotFoundException;";
  case Failure::NoClassDefFound:
    return "Ljava/lang/NoClassDefFoundError;";
  }
  not_reached();
}

// Whether a handler for `catch_type` (nullptr: every exception) catches what
// `failure` throws: the exception class itself and its superclasses do.
bool catches(const DexType* catch_type, Failure failure) {
  if (catch_type == nullptr) {
    return true;
  }
  const auto name = catch_type->str();
  if (name == exception_descriptor(failure) ||
      name == "Ljava/lang/Throwable;") {
    return true;
  }
  switch (failure) {
  case Failure::ClassNotFound:
    return name == "Ljava/lang/ReflectiveOperationException;" ||
           name == "Ljava/lang/Exception;";
  case Failure::NoClassDefFound:
    return name == "Ljava/lang/LinkageError;" || name == "Ljava/lang/Error;";
  }
  not_reached();
}

// The first handler that catches what `failure` throws from the last
// instruction of `block`, or nullptr when none does.
cfg::Block* find_handler(const cfg::ControlFlowGraph& cfg,
                         const cfg::Block* block,
                         Failure failure) {
  auto throws = cfg.get_succ_edges_of_type(block, cfg::EDGE_THROW);
  std::sort(throws.begin(), throws.end(), [](const auto* a, const auto* b) {
    return a->throw_info()->index < b->throw_info()->index;
  });
  for (const auto* e : throws) {
    if (catches(e->throw_info()->catch_type, failure)) {
      return e->target();
    }
  }
  return nullptr;
}

bool is_class_for_name(const IRInstruction* insn) {
  if (insn->opcode() != OPCODE_INVOKE_STATIC) {
    return false;
  }
  const auto* callee = insn->get_method();
  return callee == method::java_lang_Class_forName() ||
         callee == method::java_lang_Class_forName_with_loader();
}

// The string constant that is the only value source `src_index` of `insn` can
// have, or nullptr.
const DexString* get_const_string(const live_range::UseDefChains& use_defs,
                                  IRInstruction* insn,
                                  src_index_t src_index) {
  auto it = use_defs.find(live_range::Use{insn, src_index});
  if (it == use_defs.end()) {
    return nullptr;
  }
  const DexString* str = nullptr;
  for (const auto* def : it->second) {
    if (def->opcode() != OPCODE_CONST_STRING ||
        (str != nullptr && def->get_string() != str)) {
      return nullptr;
    }
    str = def->get_string();
  }
  return str;
}

// The descriptor of the class that `name`, as `Class.forName` takes it, names,
// or nullopt when `name` is not a binary class name.
std::optional<std::string> descriptor_of_binary_name(std::string_view name) {
  if (name.empty() || name.find_first_of("/[;") != std::string_view::npos) {
    return std::nullopt;
  }
  return java_names::external_to_internal(name);
}

// Relies on L31: a class under one of `closed_world_prefixes` that is missing
// from the input cannot be loaded at run time either.
bool is_absent_from_closed_world(
    std::string_view descriptor,
    const std::vector<std::string>& closed_world_prefixes) {
  if (std::none_of(
          closed_world_prefixes.begin(), closed_world_prefixes.end(),
          [&](const auto& prefix) { return descriptor.starts_with(prefix); })) {
    return false;
  }
  const auto* type = DexType::get_type(descriptor);
  return type == nullptr || type_class(type) == nullptr;
}

struct Lookup {
  IRInstruction* insn;
  Failure failure;
  // The message of the exception that the replacement throws, when it throws.
  std::string message;
};

// Replaces the instruction at `it` with code that throws a new exception of
// the type `lookup.failure` names, with `lookup.message` as its message.
// Relies on L19: the message is loaded as a string literal that the input may
// not contain.
void replace_with_throw(cfg::ControlFlowGraph& cfg,
                        const cfg::InstructionIterator& it,
                        const Lookup& lookup) {
  auto message_reg = cfg.allocate_temp();
  auto exception_reg = cfg.allocate_temp();
  const auto descriptor = exception_descriptor(lookup.failure);
  auto* exception_type = DexType::make_type(descriptor);
  auto* init = DexMethod::make_method(std::string(descriptor) +
                                      ".<init>:(Ljava/lang/String;)V");
  auto* sb =
      source_blocks::get_last_source_block_before(it.block(), it.unwrap());

  std::vector<MethodItemEntry> entries;
  entries.emplace_back(
      (new IRInstruction(OPCODE_CONST_STRING))
          ->set_string(DexString::make_string(lookup.message)));
  entries.emplace_back((new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))
                           ->set_dest(message_reg));
  if (sb != nullptr) {
    entries.emplace_back(source_blocks::clone_as_synthetic(sb));
  }
  entries.emplace_back(
      (new IRInstruction(OPCODE_NEW_INSTANCE))->set_type(exception_type));
  entries.emplace_back((new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))
                           ->set_dest(exception_reg));
  if (sb != nullptr) {
    entries.emplace_back(source_blocks::clone_as_synthetic(sb));
  }
  entries.emplace_back((new IRInstruction(OPCODE_INVOKE_DIRECT))
                           ->set_method(init)
                           ->set_srcs_size(2)
                           ->set_src(0, exception_reg)
                           ->set_src(1, message_reg));
  if (sb != nullptr) {
    entries.emplace_back(source_blocks::clone_as_synthetic(sb));
  }
  entries.emplace_back(
      (new IRInstruction(OPCODE_THROW))->set_src(0, exception_reg));

  cfg::CFGMutation mutation(cfg);
  mutation.replace_mie(it, std::move(entries));
  mutation.flush();
}

} // namespace

ResolveAbsentClassLookupsPass::Stats
ResolveAbsentClassLookupsPass::process_for_code(
    cfg::ControlFlowGraph& cfg,
    const std::vector<std::string>& closed_world_prefixes) {
  Stats stats;
  if (closed_world_prefixes.empty()) {
    return stats;
  }

  std::vector<Lookup> lookups;
  std::vector<IRInstruction*> for_name_calls;
  for (const auto& mie : cfg::InstructionIterable(cfg)) {
    auto* insn = mie.insn;
    if (is_class_for_name(insn)) {
      for_name_calls.push_back(insn);
    } else if (insn->opcode() == OPCODE_CONST_CLASS) {
      const auto descriptor = insn->get_type()->str();
      if (descriptor.starts_with('L') &&
          is_absent_from_closed_world(descriptor, closed_world_prefixes)) {
        lookups.push_back(
            Lookup{insn, Failure::NoClassDefFound,
                   "Failed resolution of: " + std::string(descriptor)});
      }
    }
  }
  if (lookups.empty() && for_name_calls.empty()) {
    return stats;
  }

  live_range::MoveAwareChains chains(cfg);
  if (!for_name_calls.empty()) {
    const auto use_defs = chains.get_use_def_chains();
    for (auto* insn : for_name_calls) {
      const auto* name = get_const_string(use_defs, insn, 0);
      if (name == nullptr) {
        continue;
      }
      auto descriptor = descriptor_of_binary_name(name->str());
      if (descriptor &&
          is_absent_from_closed_world(*descriptor, closed_world_prefixes)) {
        lookups.push_back(
            Lookup{insn, Failure::ClassNotFound, std::string(name->str())});
      }
    }
  }
  if (lookups.empty()) {
    return stats;
  }

  // Computed before anything changes; removing code only removes uses.
  const auto def_uses = chains.get_def_use_chains();
  auto is_unused = [&](IRInstruction* def) {
    auto it = def_uses.find(def);
    return it == def_uses.end() || it->second.empty();
  };

  // Relies on L12: no class loader that a replaced lookup would have asked runs
  // code that the app can observe. Relies on L14: an OutOfMemoryError or
  // StackOverflowError that the lookup could throw may happen elsewhere or not
  // at all.
  for (const auto& lookup : lookups) {
    auto it = cfg.find_insn(lookup.insn);
    if (it.is_end()) {
      // A throw that replaced an earlier lookup in the same block removed it.
      continue;
    }
    auto* block = it.block();
    cfg::Block* handler = nullptr;
    if (block->get_last_insn()->insn == lookup.insn) {
      handler = find_handler(cfg, block, lookup.failure);
    }
    IRInstruction* move_exception = nullptr;
    if (handler != nullptr) {
      auto first = handler->get_first_insn();
      if (first != handler->end() &&
          first->insn->opcode() == OPCODE_MOVE_EXCEPTION) {
        move_exception = first->insn;
        if (!is_unused(move_exception)) {
          handler = nullptr;
        }
      }
    }
    if (handler == nullptr) {
      replace_with_throw(cfg, it, lookup);
      ++stats.lookups_resolved_to_throw;
      continue;
    }

    if (move_exception != nullptr) {
      cfg.remove_insn(cfg.find_insn(move_exception, handler));
    }
    // Also removes the move-result(-pseudo) and the throw edges.
    cfg.remove_insn(it);
    auto* goto_edge = cfg.get_succ_edge_of_type(block, cfg::EDGE_GOTO);
    if (goto_edge != nullptr) {
      cfg.set_edge_target(goto_edge, handler);
    } else {
      cfg.add_edge(block, handler, cfg::EDGE_GOTO);
    }
    ++stats.lookups_resolved_to_handler;
  }
  cfg.remove_unreachable_blocks();
  return stats;
}

void ResolveAbsentClassLookupsPass::bind_config() {
  bind("closed_world_prefixes", {}, m_closed_world_prefixes,
       "Class descriptor prefixes, such as `Lkotlinx/coroutines/test/`. A "
       "class whose descriptor starts with one of them is either defined in "
       "the app or cannot be loaded at run time at all, through any class "
       "loader, including from an instrumentation APK. Redex cannot check "
       "this; list only prefixes of libraries that the app either contains "
       "or does not have at all.");
}

void ResolveAbsentClassLookupsPass::run_pass(DexStoresVector& stores,
                                             ConfigFiles& /* conf */,
                                             PassManager& mgr) {
  Stats stats;
  if (!m_closed_world_prefixes.empty()) {
    auto scope = build_class_scope(stores);
    stats = walk::parallel::methods<Stats>(scope, [&](DexMethod* method) {
      auto* code = method->get_code();
      if (code == nullptr || method->rstate.no_optimizations()) {
        return Stats{};
      }
      return process_for_code(code->cfg(), m_closed_world_prefixes);
    });
  }
  stats.report(mgr);
}

static ResolveAbsentClassLookupsPass s_pass;
