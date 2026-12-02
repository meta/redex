/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "InsertDebugInfoPass.h"

#include <array>
#include <functional>

#include "ControlFlow.h"
#include "Debug.h"
#include "DexUtil.h"
#include "PassManager.h"
#include "Show.h"
#include "Walkers.h"

namespace {

void insert_debug_info(DexMethod* method,
                       IRCode& code,
                       cfg::ControlFlowGraph& cfg) {
  always_assert_log(!code.get_debug_item(),
                    "%s has no DexPosition, but has a DexDebugItem %s",
                    SHOW(method),
                    SHOW(code.cfg()));
  code.set_debug_item(std::make_unique<DexDebugItem>());
  auto* block = cfg.entry_block();
  auto last_param = block->get_last_param_loading_insn();
  auto artificial_pos = std::make_unique<DexPosition>(
      DexString::make_string(show_deobfuscated(method)),
      DexString::make_string("UnknownSource"), 0);
  if (last_param == block->end()) {
    cfg.insert_before(block->to_cfg_instruction_iterator(
                          block->get_first_non_param_loading_insn()),
                      std::move(artificial_pos));
  } else {
    cfg.insert_after(block->to_cfg_instruction_iterator(
                         block->get_last_param_loading_insn()),
                     std::move(artificial_pos));
  }
}

namespace entry_cover {

enum class CoverResult {
  kNotNeeded,
  kDone,
  kFileAmbiguity,
  kNoPosition,
};

using FindResultType =
    std::variant<const DexPosition*, std::monostate, CoverResult>;

FindResultType find_smallest_pos_filtered(cfg::ControlFlowGraph& cfg,
                                          const auto& filter_fn) {
  std::optional<const DexPosition*> smallest_pos{};
  for (const auto* b : cfg.blocks_view()) {
    for (const auto& mie : *b) {
      if (mie.type == MFLOW_POSITION) {
        if (!filter_fn(mie.pos.get())) {
          continue;
        }

        if (!smallest_pos) {
          smallest_pos = mie.pos.get();
          continue;
        }

        const auto* pos = mie.pos.get();
        if (pos->file != (*smallest_pos)->file) {
          return CoverResult::kFileAmbiguity;
        }
        if (pos->line < (*smallest_pos)->line) {
          smallest_pos = pos;
        }
      }
    }
  }
  if (smallest_pos) {
    return *smallest_pos;
  }
  return std::monostate{};
}

CoverResult maybe_insert(DexMethod* method, cfg::ControlFlowGraph& cfg) {
  auto* entry_block = cfg.entry_block();
  auto needs_injection = [entry_block]() {
    for (const auto& mie : *entry_block) {
      if (mie.type == MFLOW_POSITION) {
        return false;
      }
      if (mie.type == MFLOW_OPCODE &&
          !opcode::is_a_load_param(mie.insn->opcode())) {
        return true;
      }
    }
    return true;
  }();
  if (!needs_injection) {
    return CoverResult::kNotNeeded;
  }

  auto smallest_pos = [&cfg, method]() -> FindResultType {
    // Not input to validate: the walk hands over only the methods of the
    // scope's classes, so `get_class()` names a class in scope, which
    // `type_class` always finds.
    const auto* cls = type_class(method->get_class());
    redex_assert(cls != nullptr);
    // Null when the class has no SourceFile; then no position matches it.
    const auto* own_file = cls->get_source_file();
    auto name = show(method);
    std::string_view name_view(name);
    auto is_own_name = [&name_view](const DexPosition* pos) {
      return pos->method != nullptr && pos->method->str() == name_view;
    };
    // Only outermost positions (no parent) can be the method's own line: the
    // chosen position is copied without its parent, so an inlined frame would
    // become a frame of this method. Among them, prefer
    // - the method's name in the file that declares it: decoding Kotlin
    //   SourceDebugExtension gives the method's name to every position,
    //   including lines kotlinc mapped to another file without a call site
    //   (lambdas copied into a regenerated object, `fake.kt` markers);
    // - the method's name in any file: a regenerated object declares the
    //   inline function's file but holds lambda code from the caller's file,
    //   and an input ProGuard map can replace a position's file with one
    //   guessed from its method's class;
    // - any name: an input ProGuard map renames positions to the original
    //   methods.
    const std::array<std::function<bool(const DexPosition*)>, 3> filters{{
        [&](const DexPosition* pos) {
          return pos->parent == nullptr && pos->file == own_file &&
                 is_own_name(pos);
        },
        [&](const DexPosition* pos) {
          return pos->parent == nullptr && is_own_name(pos);
        },
        [](const DexPosition* pos) { return pos->parent == nullptr; },
    }};
    for (const auto& filter : filters) {
      auto smallest = find_smallest_pos_filtered(cfg, filter);
      if (std::holds_alternative<const DexPosition*>(smallest)) {
        return smallest;
      }
    }

    // Generically find
    return find_smallest_pos_filtered(cfg,
                                      [](const DexPosition*) { return true; });
  }();

  if (std::holds_alternative<CoverResult>(smallest_pos)) {
    return std::get<CoverResult>(smallest_pos);
  }
  if (std::holds_alternative<std::monostate>(smallest_pos)) {
    return CoverResult::kNoPosition;
  }

  auto it = entry_block->get_first_non_param_loading_insn();
  const auto* pos = std::get<const DexPosition*>(smallest_pos);
  cfg.insert_before(
      entry_block, it,
      std::make_unique<DexPosition>(pos->method, pos->file, pos->line));
  return CoverResult::kDone;
}

} // namespace entry_cover
} // namespace

void InsertDebugInfoPass::run_pass(DexStoresVector& stores,
                                   ConfigFiles& /*conf*/,
                                   PassManager& mgr) {
  std::atomic<uint32_t> patched_method = 0;
  std::atomic<uint32_t> entry_injected = 0;
  std::atomic<uint32_t> entry_injection_failed = 0;
  std::atomic<uint32_t> entry_injection_no_position = 0;
  walk::parallel::code(build_class_scope(stores),
                       [&](DexMethod* method, IRCode& code) {
                         always_assert(code.cfg_built());
                         auto& cfg = code.cfg();

                         // First check whether entry cover is needed. If so,
                         // or if it fails, it still means the method has
                         // debug info, so can skip the injection.
                         {
                           using namespace entry_cover;
                           auto res = entry_cover::maybe_insert(method, cfg);
                           switch (res) {
                           case CoverResult::kNotNeeded:
                             return;
                           case CoverResult::kDone:
                             entry_injected++;
                             return;
                           case CoverResult::kFileAmbiguity:
                             entry_injection_failed++;
                             return;
                           case CoverResult::kNoPosition:
                             entry_injection_no_position++;
                             // Fall through to generic insertion.
                             break;
                           }
                         }

                         patched_method++;
                         insert_debug_info(method, code, cfg);
                       });

  mgr.set_metric("patched_method", patched_method);
  mgr.set_metric("entry_injected", entry_injected);
  mgr.set_metric("entry_injection_failed", entry_injection_failed);
  mgr.set_metric("entry_injection_no_position", entry_injection_no_position);
}

static InsertDebugInfoPass s_pass;
