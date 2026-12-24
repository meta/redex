/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstddef>
#include <cstdint>
#include <limits>
#include <span>
#include <vector>

namespace iodi {

inline constexpr size_t kMaxInflatedSize = size_t{2} * 1024 * 1024;
inline constexpr size_t kMaxBucketInflatedSize = size_t{8} * 1024;
// What one byte of an IODI program costs against one byte of normal debug info
// unless the app configures `iodi_program_byte_weight`: both count as written.
inline constexpr double kDefaultProgramByteWeight = 1.0;

// One emitted IODI debug program. It maps the instruction offsets [0, size)
// of every method assigned to it onto consecutive lines, so dexlayout inflates
// `size * user_count` entries for it.
struct Program {
  uint32_t size{0};
  uint32_t user_count{0};
  // Bytes `DexDebugItem::encode` writes for this program.
  size_t encoded_size{0};
};

// Programs and method assignments for one arity.
//
// `program_of_method` follows the input order. Entries before
// `first_iodi_index` are `kNoProgram`; later entries index a sufficiently
// large entry in `programs`. Equal-sized programs remain distinct.
//
// If programs are not required, `programs` is empty, `first_iodi_index` is 0,
// and every method maps to `kNoProgram`; callers emit no debug info.
struct Plan {
  static constexpr size_t kNoProgram = std::numeric_limits<size_t>::max();

  std::vector<Program> programs;
  std::vector<size_t> program_of_method;
  size_t first_iodi_index{0};
  // Entries dexlayout inflates for this arity: the sum of `size * user_count`
  // over `programs`.
  size_t total_inflated_footprint{0};
  // Debug bytes this plan costs: the emitted programs plus the normal debug
  // programs of the excluded methods.
  size_t total_debug_size{0};
  // What the plan minimizes: the normal debug bytes of the excluded methods
  // plus `program_byte_weight` times the bytes of the emitted programs. At the
  // default weight it equals `total_debug_size`.
  double cost{0};
};

// Plans the IODI programs for the methods of one arity. `method_sizes` holds
// their instruction sizes, ordered from largest to smallest, and
// `normal_debug_sizes` the encoded size of each method's normal debug program,
// in the same order. `param_size` and `line_start` are the encoding parameters
// shared by every program of the arity.
//
// `kMaxBucketInflatedSize` bounds each individual program, except that a
// method larger than that bound gets a program of its own, and
// `max_inflated_size` bounds their total.
//
// Chooses the lowest `Plan::cost` among suffixes that satisfy both limits.
// It does not optimize over arbitrary subsets. Equal-size boundaries may be
// rebalanced to reduce inflation without changing encoded size.
//
// `program_byte_weight` prices a byte of an IODI program against a byte of
// normal debug info. A program maps each instruction offset to the next line,
// so its entries are one repeated byte: an app whose dex ships compressed pays
// far less for them than for normal debug info and can weigh them below 1.
// It must be finite and not negative.
//
// When `requires_iodi_programs` is false no program is emitted, so there is no
// inflation to bound and no method to exclude.
Plan plan_programs(std::span<const uint32_t> method_sizes,
                   std::span<const uint64_t> normal_debug_sizes,
                   uint32_t param_size,
                   uint32_t line_start,
                   bool requires_iodi_programs,
                   size_t max_inflated_size = kMaxInflatedSize,
                   double program_byte_weight = kDefaultProgramByteWeight);

// The largest step a sparse IODI program takes with one line entry: a special
// opcode advances the line by at most 10, and in a sparse program the line
// advances with the instruction offset.
inline constexpr uint32_t kMaxSparseStep = 10;

// A method the dense plan leaves out, as a candidate user of a sparse program.
struct SparseCandidate {
  // Instruction offsets at which the method's positions start, ascending and
  // distinct, starting with 0: the offsets the debug line map records for it.
  std::vector<uint32_t> boundaries;
  // Bytes of the method's normal debug program.
  uint64_t normal_debug_size{0};
};

// One sparse IODI program. It has a line entry at each offset in `boundaries`,
// the union of its users' boundaries, plus intermediate entries where a gap
// takes several steps; as in a dense program, each entry's line is its offset
// plus the program's line start. ART and the symbolicator
// both resolve an offset to the last entry at or before it, so a user's
// reported line lies between its own last boundary and the offset, and maps
// back to the same position: the entries the other users add are harmless.
struct SparseProgram {
  // Indices into the candidates, ascending.
  std::vector<size_t> users;
  std::vector<uint32_t> boundaries;
  // Position entries the program emits; dexlayout inflates them once per user.
  size_t entries{0};
  // Bytes `DexDebugItem::encode` writes for the program.
  size_t encoded_size{0};
};

struct SparsePlan {
  std::vector<SparseProgram> programs;
  // Entries dexlayout inflates for `programs`: the sum of entries times users.
  size_t total_inflated_footprint{0};
  // Bytes `DexDebugItem::encode` writes for `programs`.
  size_t total_encoded_size{0};
  // The users' normal debug bytes minus the bytes of their programs.
  size_t saved_size{0};
};

// Whether a sparse program crosses a gap of `gap` instruction offsets with
// DBG_ADVANCE_PC and DBG_ADVANCE_LINE before a single line entry, rather than
// with line entries of up to kMaxSparseStep offsets each. It picks whichever
// writes fewer bytes, and the advance opcodes on a tie, since they emit fewer
// entries for dexlayout to inflate.
bool sparse_gap_uses_advance(uint32_t gap);

// Groups the candidates of one arity, in the given order, into sparse programs.
// `param_size` and `line_start` are the encoding parameters shared by the
// arity's programs.
//
// Consecutive candidates join a group while its entries times its users stay
// within kMaxBucketInflatedSize and the inflation left; groups are not searched
// beyond that. A group
// becomes a program only when it has at least two users, its program costs
// fewer bytes than its users' normal debug programs, and the plan's footprint
// stays within `max_inflated_size`, the part of the arity's inflation limit the
// dense programs leave. Program bytes count in full: unlike a dense program,
// whose entries are one repeated byte, a sparse program carries the same offset
// steps as normal debug info.
SparsePlan plan_sparse_programs(std::span<const SparseCandidate> candidates,
                                uint32_t param_size,
                                uint32_t line_start,
                                size_t max_inflated_size);

} // namespace iodi
