/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

#include "DeterministicContainers.h"
#include "IROpcode.h"
#include "RedexPropertyChecker.h"

class DexMethod;
class DexProto;

namespace redex_properties {

/*
 * Reports each method marked `no_optimizations` whose code a pass changed.
 *
 * A method can be marked `no_optimizations` by the
 * `no_optimizations_annotations` or `no_optimizations_blocklist` options, or by
 * an earlier pass. Moving a field or method that a marked method references
 * changes that method's code too. Passes must leave a marked method's code as
 * written, apart from a few exceptions such as filling in a placeholder method.
 * This checker reports where they do not. The first check, before any pass,
 * takes a fingerprint of the code of every marked method. To find when a change
 * appeared, each check after a pass, before register allocation, compares the
 * fingerprints of the methods marked at both that check and the previous one.
 * When `changed_kinds` finds a reportable difference, one report line names
 * the pass that just ran, the method and the kinds; allowed edits are
 * reported too, apart from the rewrites of build-time ids that
 * `changed_kinds` does not count as changed instructions. Saving
 * the new fingerprints keeps the next pass from reporting the same change. A
 * newly marked method gets its first fingerprint without a report line. A
 * method that is deleted or loses its mark drops out of later comparisons, and
 * its earlier report lines stay.
 *
 * `RegAllocPass` and `FastRegAllocPass` assign registers even in marked
 * code, so either allocator destroys the property. The checker reports no
 * edits by the allocator or by any later pass. For example,
 * `CopyPropagationPass` may later remove redundant moves in a marked method.
 *
 * The comparison ignores source blocks, debug information other than
 * positions, and in-place renames of classes and members (see
 * `Fingerprint`): none of these alone triggers a report.
 *
 * The checker only reports and never fails the build: as the pass metric
 * `no_optimizations_methods_changed`, in the metafile
 * `redex-no-optimizations-changes.txt` (one line per change), and in the
 * metafile `redex-no-optimizations-changes-code.txt` (each changed method's
 * code before and after). Like every property checker, it runs only with
 * `check_properties_deep`.
 */
class NoOptimizationsCodeUnchangedChecker : public PropertyChecker {
 public:
  NoOptimizationsCodeUnchangedChecker()
      : PropertyChecker(names::NoOptimizationsCodeUnchanged) {}

  void run_checker(DexStoresVector& stores,
                   ConfigFiles& conf,
                   PassManager& mgr,
                   bool established) override;

  // One instruction other than a move-result-pseudo, as `changed_kinds`
  // compares it.
  struct InstructionKey {
    // The opcode and non-register operands, hashed as for `instructions`.
    size_t hash{0};
    IROpcode opcode{};
    // The literal of a `const` or an injection id, or the static value of
    // the final field an `sget` reads, if that value is an `int`.
    std::optional<int64_t> value;
  };

  // The parts of a method's code that a change can touch. Each hash covers
  // the method's CFG after `ControlFlowGraph::simplify()`, which the
  // `PassManager` applies to every method after every pass. Block order is
  // depth-first preorder from the entry block, taking each block's edges by
  // type, case key and catch index. It depends only on the blocks and their
  // edges, not on block ids, which a rebuilt CFG renumbers.
  struct Fingerprint {
    const DexProto* proto{nullptr};
    // The hash covers opcodes and non-register operands; reordering the
    // instructions leaves it unchanged. For a field access, the hash includes
    // the field reference's address, class and type. For an ordinary invoke,
    // it includes the method reference's address, class and prototype. For
    // `invoke-polymorphic`, it includes the addresses of the method reference
    // and the call-site prototype. For `invoke-custom`, the operand
    // contributes only the call-site address. In-place renames are ignored: a
    // keep rule can protect a name, but `no_optimizations` does not.
    size_t instructions{0};
    // The same, in block order: sees instructions that only moved.
    size_t order{0};
    // The instructions in block order, for `changed_kinds` to tell a rewrite
    // of a build-time id from any other change.
    std::vector<InstructionKey> keys;
    // Blocks, how many instructions each holds (an instruction and its
    // move-result-pseudo count as one), and edges, in block order. An edge's
    // target counts by its place in block order. A change that keeps the
    // shape of the graph from the entry block, with the same edges and the
    // same instruction count in each block, leaves this hash unchanged, as
    // swapping the targets of the `if` in `reports_swapped_targets` does;
    // `order`, `registers` or `positions` can still change.
    size_t control_flow{0};
    // Source and destination registers, in block order; the destination of
    // a move-result-pseudo counts with the instruction whose result it
    // stores.
    size_t registers{0};
    // Positions (line, file, method, and the immediate caller's position for
    // inlined code), in block order. Only the sequence of positions is hashed,
    // not which instructions they label: moving a position past instructions
    // without changing that sequence leaves the hash unchanged.
    size_t positions{0};
    // The code as `show` prints it, for the report.
    std::string code;
  };

  // The kinds of change between two fingerprints, most important first:
  // "instructions" (or else "order"), "signature", "control flow",
  // "registers", "positions".
  //
  // Three rewrites of a build-time id do not count as changed instructions.
  // An injection id (`IOPCODE_INJECTION_ID`) holds an id that Redex may
  // renumber at build time, such as a dependency-injection id. When every
  // instruction is unchanged or one of these rewrites, neither
  // "instructions" nor "order" is reported:
  // - an `sget` of a final `int` field replaced by an injection id holding
  //   the field's static value;
  // - an injection id given another value;
  // - an injection id lowered to a `const` with the same value.
  // Every occurrence of one old injection id in the method must end up with
  // the same value, whether renumbered or lowered.
  // The checker assumes that only passes that handle build-time ids create
  // injection ids, so it trusts an injection id to mark one; it does not
  // check which target the number selects. The other kinds are compared as
  // usual: inside a `try`, the `sget` can throw and so ends its block, and its
  // replacement can change the blocks and their edges (a handler that becomes
  // unreachable is removed), which is reported. A read replaced directly by a
  // `const` is reported too.
  static std::vector<std::string> changed_kinds(const Fingerprint& before,
                                                const Fingerprint& after);

 private:
  UnorderedMap<const DexMethod*, Fingerprint> m_fingerprints;
  std::vector<std::string> m_changes;
  std::vector<std::string> m_changed_code;
};

} // namespace redex_properties
