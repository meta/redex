/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>

/*
 * Stable names for compiler-numbered classes.
 *
 * Compilers number the classes they synthesize, and the number is a position:
 * javac's `Feed$1` and `Feed$1Local`, kotlinc's `Feed$bind$1`, D8's
 * `Feed$$ExternalSyntheticLambda0`. A lambda added above another one renumbers
 * it, and the old name now denotes a different class. Lists built from
 * profiles that are merged by class name over many builds (betamaps, class
 * lists, class frequencies, the dead-class list) therefore drift. A stable
 * name names such a class by its code instead.
 *
 * Format: `<prefix>#` and 86 fixed-width characters, read by position. `kind`
 * is one lowercase letter (`Kind`); the other four fields are unsigned numbers
 * in the fixed-width lowercase base32 of `util/StableHash.h` (most significant
 * bit first, zero bits on the left):
 *
 *   <prefix>#<body:13><kind:1><site:7><host:13><sketch:52>
 *
 * - prefix: the deobfuscated internal name up to, not including, the `$` of
 *   its first segment that carries a compiler ordinal (`ordinal_prefix`):
 *   `com/x/Feed$bind$1` -> `com/x/Feed$bind`; a D8 synthetic keeps the `$`
 *   before its own segment: `com/x/Feed$$ExternalSyntheticLambda3` ->
 *   `com/x/Feed$`. Its bytes are the name's bytes as Redex holds them, not
 *   recoded: from a dex, modified UTF-8, where a supplementary character is
 *   two 3-byte surrogates (UTF-8 spells it in 4 bytes); from a ProGuard map,
 *   the map's bytes.
 * - body: FNV-1a 64 of the class's canonical rendering.
 * - kind: `d` D8-style synthetic, `k` Kotlin function or continuation, `a`
 *   anonymous, `o` other (`Kind`).
 * - site: FNV-1a 32 of the normalized name of the method the class's
 *   `EnclosingMethod` annotation names (empty when there is none).
 * - host: FNV-1a 64 of the rendering without its origin annotations.
 * - sketch: 32 slots of 8 bits, a MinHash of the rendering's tokens without
 *   origin; the fraction of equal slots of two names estimates how much of
 *   their renderings they share (`similarity`).
 *
 * Why five fields: group exact matches by `prefix#body`, not by body alone.
 * Within a prefix, kind and site narrow the search after an edit; overloaded
 * methods can still share a site. Compare sketches to rank similar candidates.
 * Compare host hashes when only the enclosing declaration changed. One hash
 * cannot do both exact and edit-tolerant matching: a fine one loses every
 * edited class, a coarse one merges siblings. The five fields cost 86
 * characters per name.
 *
 */
namespace stable_class_key {

inline constexpr char SEPARATOR = '#';
inline constexpr size_t SKETCH_SLOTS = 32;
inline constexpr size_t SKETCH_SLOT_BITS = 8;
// Field widths in characters; the .cpp checks the four base32 widths against
// `stable_hash::base32_width`.
inline constexpr size_t BODY_WIDTH = 13;
inline constexpr size_t KIND_WIDTH = 1;
inline constexpr size_t SITE_WIDTH = 7;
inline constexpr size_t HOST_WIDTH = 13;
inline constexpr size_t SKETCH_WIDTH = 52;
// Characters after `#`.
inline constexpr size_t SUFFIX_WIDTH =
    BODY_WIDTH + KIND_WIDTH + SITE_WIDTH + HOST_WIDTH + SKETCH_WIDTH;

enum class Kind : char {
  // A D8 synthetic (its prefix ends in `$`), or a synthetic class without an
  // `InnerClass` annotation.
  D8_LAMBDA = 'd',
  // A subclass of Kotlin's `Lambda`, a `SuspendLambda` or continuation, or an
  // implementation of a Kotlin `FunctionN`/`SuspendFunctionN` interface.
  KOTLIN = 'k',
  // An `InnerClass` annotation without a name.
  ANONYMOUS = 'a',
  OTHER = 'o',
};

/*
 * The name of `descriptor` (`La/b/C$1;`) up to, not including, the `$` that
 * starts its first segment carrying a compiler ordinal: a segment that starts
 * with a digit (javac, kotlinc), or that contains `ExternalSynthetic` or
 * `InternalSynthetic` and ends in a digit (D8). The first segment of the
 * simple name is never one, even when it starts with `$`. The class name ends
 * before a `#`, so a stable name's suffix is not searched. nullopt when there
 * is no such segment.
 *
 * The rule goes by spelling, not provenance: a nested class a developer names
 * `Feed$MyExternalSynthetic2` gets the prefix `Feed` too, and is then named by
 * its code like a compiler-numbered class.
 */
std::optional<std::string_view> ordinal_prefix(std::string_view descriptor);

inline bool has_compiler_ordinal(std::string_view descriptor) {
  return ordinal_prefix(descriptor).has_value();
}

// What the input shows of how a method is declared.
enum class MethodKind { UNKNOWN, INSTANCE, STATIC };

// Whether the method with the given simple name, in the member's class, is an
// instance or a static method, or `UNKNOWN` when the input does not show it.
using MethodKindOf = std::function<MethodKind(std::string_view)>;

// Returns `name`, a method's simple name, with compiler ordinals and Kotlin
// module suffixes normalized. A numbered synthetic member (`lambda$f$N`,
// `...$lambda$N`, `...$lambda-N`, `access$N`) has its number replaced by `#`;
// any `$r8$lambda$...` becomes `$r8$lambda$#`. A trailing `$<owner>` (`/`
// spelled `-`, as in D8's `lambda$f$N$<owner>` or kotlinc's multifile
// `f$lambda$N$<part>`) is stripped first, when what is left is still numbered.
// Otherwise a Kotlin module suffix becomes `$MOD`.
//
// kotlinc appends the module name, which the build chooses, to an `internal`
// member (`getItems$feed_release`), so the name changes between builds of
// unchanged code. It also lifts a local function out of `f` as a static method
// named `f$<local>` (`doFling$toOffset`). Because spelling alone cannot
// separate the two, only an instance method (`kind_of(name)` is `INSTANCE`)
// gets `$MOD`; a `@JvmStatic` copy of an `internal` member keeps its suffix.
// `$MOD` also requires a single `$` not at index 0, a suffix that is neither
// all digits nor another compiler suffix (`$delegate`, `$p`, ...), and a name
// not starting with `access$` or `lambda$`. The static helpers
// `<member>$default` and `<member>$annotations` keep the member's suffix before
// their own and follow `kind_of(<member>)`. The caller supplies `kind_of` for
// the declaration the helper belongs to (or `UNKNOWN` if ambiguous), so
// `draw$ui_graphics$default` becomes `draw$MOD$default` when `draw$ui_graphics`
// is an instance method. `UNKNOWN` or no `kind_of` keeps the suffix. JLS 3.8
// recommends reserving `$` for generated names. Redex cannot tell who wrote a
// name: a handwritten instance method matching the rule also gets `$MOD`.
// `owner`: the spelling of the member's class that a suffix may name, or empty
// when unknown.
std::string normalize_member_name(std::string_view name,
                                  std::string_view owner = {},
                                  const MethodKindOf& kind_of = {});

struct StableName {
  // Internal form without `L` and `;`: `com/x/Feed$bind`.
  std::string prefix;
  uint64_t body{0};
  Kind kind{Kind::OTHER};
  uint32_t site{0};
  uint64_t host{0};
  std::array<uint8_t, SKETCH_SLOTS> sketch{};

  // `prefix#` and the 86 characters.
  std::string str() const;
  // `L` + `str()` + `;`, the form list readers compare after normalizing their
  // rows (a betamap's `com/x/Feed#....class` and a dead-class row's
  // `com.x.Feed#...` both become `Lcom/x/Feed#...;`).
  std::string descriptor() const;

  // Parses a name `descriptor()` writes, or returns nullopt. Rejects a missing
  // `#`; a prefix that cannot start a class name Redex holds (empty, an empty
  // `/` segment, or any of `. ; [ ( ) : ,`, space, newline, NUL); a suffix of
  // the wrong length; non-canonical or non-lowercase base32; and a kind other
  // than `d`, `k`, `a`, `o`. Every prefix `ordinal_prefix` takes from the name
  // of a class Redex holds parses, including one with a character dex forbids,
  // which a ProGuard map can spell.
  static std::optional<StableName> parse_descriptor(std::string_view text);

  // Equal slots / SKETCH_SLOTS.
  double similarity(const StableName& other) const;

  friend bool operator==(const StableName&, const StableName&) = default;
};

} // namespace stable_class_key
