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
#include <iosfwd>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "DeterministicContainers.h"
#include "DexAccess.h"

class DexClass;
class DexType;
using Scope = std::vector<DexClass*>;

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
 * - body: FNV-1a 64 of the class's canonical rendering (below).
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
 * Contract (the invariant every reader relies on): every field is computed only
 * from the prefix and the canonical rendering, so two classes with the same
 * prefix and the same rendering get byte-identical names, in any build, in any
 * class, method or thread order. Readers group rows by `prefix#body`. For a
 * fixed prefix, two classes that the renderer spells identically get the same
 * remaining fields. Equal 64-bit body hashes stand for equal text unless the
 * hash collides. Equal names do not mean identical code: the rendering leaves
 * out what the rules below say, such as the prototype of another class's
 * method, so two callbacks calling `Sink.put(false)` and `Sink.put(0)` render
 * alike.
 *
 * Canonical rendering (`Renderer::render`), computed on the input as decoded,
 * in linear (non-CFG) IR, with names as the input spells them (a CFG round
 * trip lays code out anew):
 * - Types by simple name; a primitive is `:` and its Java keyword (`:int`), the
 *   class's own type `:SELF`, and a type whose name carries a compiler ordinal
 *   `NUM:<simple prefix>`. Neither dex nor a ProGuard map lets a name contain
 *   `:`, so no class name can collide with these, not even a Kotlin class named
 *   `int` or a class named `SELF`. An array is its rank in `[` and its element
 *   type rendered by these rules. A prototype lists its parameter types each
 *   followed by `,`.
 * - A method by simple owner and normalized name, a field by simple owner and
 *   name. The owner is the class the reference names; the prototype or field
 *   type is added only when that class is the rendered class itself. A member's
 *   name comes from its resolved definition's deobfuscated simple name, so
 *   obfuscated names that swap between builds do not matter; a reference
 *   without a definition keeps its own name.
 * - Normalized member names (`normalize_member_name`): a numbered synthetic
 *   member (`lambda$f$N`, `$r8$lambda$...`, `...$lambda$N`, `...$lambda-N`,
 *   `access$N`) ends in `#`; a kotlinc lambda nested in other lambdas also
 *   has their numbers replaced by `#` (`f$lambda$2$lambda$1` becomes
 *   `f$lambda$#$lambda$#`). D8's `lambda$f$N$<owner>` and kotlinc's
 *   `f$lambda$N$<part>` lose the suffix naming their own class, tried as the
 *   dex or deobfuscated name, whole or simple, but only when what is left is
 *   numbered. A Kotlin module suffix becomes `$MOD` only on a known instance
 *   method: the definition decides, else the use (`invoke-static` or a static
 *   method handle: static; `invoke-polymorphic` and annotation references:
 *   unknown; any other invoke: instance). A `$default` helper follows the
 *   method whose receiver, arguments and return type it forwards; an
 *   `$annotations` helper follows the methods of its member's name; if those
 *   differ in kind, the helper keeps its suffix. Every other name is kept as
 *   spelled. `EnclosingMethod` names its method's declaration, not an inherited
 *   method. kotlinc numbers the `$EnumSwitchMapping$N` fields of a
 *   `$WhenMappings` class in the order it compiles `when`s over different
 *   enums; such a field is named by its content,
 *   `$EnumSwitchMapping$#{<enum>:<constant>=<case>,...}`, when its class's
 *   static initializer has the shape kotlinc writes, and keeps its name
 *   otherwise.
 * - A reference in code (an instruction's operand, also inside a method handle
 *   or a call site's arguments) to a numbered synthetic member or `$r8$lambda$`
 *   bridge renders that member's name as `L:` and its base32 body digest, when
 *   the definition the reference resolves to has code in the scope. First hash
 *   each numbered method with its callees written by normalized name. Then hash
 *   it again using those first hashes for numbered callees. A D8 `$r8$lambda$`
 *   bridge thus reflects its `lambda$f$N` body, without following a third body
 *   or recursing around a cycle. A member without code (native, abstract, or
 *   outside the scope) keeps its normalized name, as does the `EnclosingMethod`
 *   origin.
 * - Code: IR instructions, with `p<i>` for the i-th parameter (receiver first)
 *   and `v<n>` for other registers, plus literals and every reference
 *   (`invoke-polymorphic` also adds its call site's prototype). Strings render
 *   as `s:<length>:<bytes>`, so no string can mimic other items. Branch,
 *   switch, try and catch targets are ordinals over rendered instructions. A
 *   conditional branch over a `goto` that nothing else targets renders as the
 *   inverted branch to the `goto`'s target, the form D8 writes when the target
 *   is in range. Positions, debug entries, source blocks and parameter loads
 *   are left out.
 * - Plumbing: when the class has a behavioral method (one with code that is
 *   not a constructor or static initializer), constructors,
 *   static initializers and field declarations are left out; accesses to the
 *   class's own fields still name the field and its type.
 * - `static-values 1` when some static field has a nonzero static value, else
 *   `static-values 0`, even when field declarations are left out.
 * - Origin: only `EnclosingMethod` (simple owner and normalized name),
 *   `EnclosingClass` and `InnerClass`; never Kotlin `@Metadata` or any other
 *   annotation.
 * - Members and origin entries in sorted order of their rendered text.
 *
 * If a rule change alters a class's body hash, list rows written with the old
 * name stop matching that class exactly. So change a rule only together with a
 * re-measurement on build pairs.
 *
 * Twins: classes with the same prefix and rendering (identical lambdas in one
 * method) share a name; a reader applies a row to all of them.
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
// any `$r8$lambda$...` becomes `$r8$lambda$#`. A kotlinc lambda nested in
// other lambdas also carries their numbers, and each becomes `#`:
// `f$lambda$2$lambda$1` becomes `f$lambda$#$lambda$#`. A trailing `$<owner>`
// (`/` spelled `-`, as in D8's `lambda$f$N$<owner>` or kotlinc's multifile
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
// Renderers pass only method names here, never field names, so javac's
// captured-variable fields `val$a` and `val$b` stay apart.
// `owner`: the spelling of the member's class that a trailing `$<owner>` may
// name, or empty when unknown. An empty `owner` strips no owner suffix, so
// `lambda$f$0$com-x-Feed$Inner` keeps its `0`.
std::string normalize_member_name(std::string_view name,
                                  std::string_view owner = {},
                                  const MethodKindOf& kind_of = {});

// Whether `name`, of a member of `owner` (as for `normalize_member_name`), is a
// numbered synthetic member or a `$r8$lambda$` bridge, whose numbers or suffix
// `normalize_member_name` replaces with `#`.
bool is_numbered_synthetic_member(std::string_view name,
                                  std::string_view owner = {});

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
  // `L` + `str()` + `;`, the form of the key file and the form list readers
  // compare after normalizing their rows (a betamap's `com/x/Feed#....class`
  // and a dead-class row's `com.x.Feed#...` both become `Lcom/x/Feed#...;`).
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

// A class's canonical rendering and the facts its name is derived from.
struct Rendering {
  // The whole rendering; the body digest covers exactly these bytes. Origin
  // lines come last, from `origin_offset` on.
  std::string text;
  size_t origin_offset{0};
  // Normalized name of the `EnclosingMethod`, or empty.
  std::string enclosing_name;
  // Tokens of the rendering without origin: supertype, interfaces, fields,
  // method signatures and one per rendered instruction (left-out instructions
  // add none).
  std::vector<std::string> sketch_tokens;
  DexAccessFlags access{};
  std::string super_name;
  std::vector<std::string> interface_names;
  bool has_inner_class{false};
  bool inner_class_is_anonymous{false};
};

/*
 * Renders classes of one scope. The constructor scans every class of `scope`
 * once to decide what each class's rendering leaves out. A rendering is
 * deterministic for fixed linear input, deobfuscated names and loaded
 * definitions of app and external classes: references resolve through the
 * loaded hierarchy, which can hold classes outside `scope`. Call before
 * building a control-flow graph. The constructor and `render` reject code still
 * in graph form; neither detects an instruction list reordered by an earlier
 * graph round trip. Thread-safe after construction. The constructor also
 * computes the content of `$EnumSwitchMapping$N` arrays and, in two rounds,
 * the body digests of numbered synthetic members.
 */
class Renderer {
 public:
  explicit Renderer(const Scope& scope);
  ~Renderer();
  Renderer(const Renderer&) = delete;
  Renderer& operator=(const Renderer&) = delete;

  // Requires `cls` to be a class of the scope.
  Rendering render(const DexClass* cls) const;

 private:
  struct Impl;
  std::unique_ptr<Impl> m_impl;
};

StableName derive(std::string_view prefix, const Rendering& rendering);

// The prefix `compute` uses, taken from the deobfuscated class name if there is
// one, else from the dex name.
std::optional<std::string_view> class_prefix(const DexClass* cls);

// The stable name of `cls`, or nullopt when its name carries no compiler
// ordinal. With `sketch_items`, also stores there the sketch item count
// (`Rendering::sketch_tokens`) of the class's rendering whenever it returns a
// name.
std::optional<StableName> compute(const Renderer& renderer,
                                  const DexClass* cls,
                                  uint32_t* sketch_items = nullptr);

// Stable names of every class of `scope` whose name carries a compiler ordinal.
// Requires linear code. With `sketch_items`, clears it and stores one sketch
// item count per named class; `Index` needs them for the sketch margin.
UnorderedMap<const DexClass*, StableName> compute_all(
    const Scope& scope,
    UnorderedMap<const DexClass*, uint32_t>* sketch_items = nullptr);

/*
 * The resolver: maps the stable-name rows of one list to classes of the build
 * Redex optimizes. Call it once per logical list (one betamap, say), before
 * merging lists and before translating names with a ProGuard map, so that only
 * rows of the same list compete. A row that is not a valid stable name comes
 * back `UNMATCHED`; readers look up ordinary class names themselves.
 *
 * A match is evidence, not identity. `EXACT` needs the same prefix and body
 * digest, a hash of a rendering that names other classes by their simple names,
 * so code that calls `p.Hooks.hit()` matches code that calls `q.Hooks.hit()`. A
 * site is the prefix, kind and hash of the declaring method's name, so
 * overloads share a site. The outer class (`outer_class`) is a spelling rule,
 * not proof of nesting: unrelated top-level classes `Feed$East` and `Feed$West`
 * both give `Feed`.
 *
 * Steps:
 * 1. Distinct rows first: a row repeated in a list is resolved once.
 * 2. Exact: every class with the row's prefix and body (twins included).
 *    Those classes are claimed.
 * 3. Site, for a row step 2 left, among the classes with its prefix, kind and
 *    site: if exactly one class has them, step 2 did not claim it, and no
 *    other unresolved row has them, the row takes it (`SITE`) when at least 2
 *    of its 32 slots equal the row's; with fewer the row is `AMBIGUOUS` and
 *    the class stays unclaimed. In other cases the best class must match at
 *    least half the slots. This row must beat its runner-up class by at least
 *    the margin. On the best class, it must also beat every other unresolved
 *    row at this site by that margin. A tie for best does not produce a
 *    `SKETCH` match. The margin is max(0.1, 2 / (n + 2)) for the best class's n
 *    sketch items, a heuristic chosen by measurement: one edited item can
 *    change a larger share of a small class's sketch. A lead that is convincing
 *    for a large class can therefore occur by chance for a small one. The row's
 *    own count is not in its name; the best class's stands for it. From 18
 *    items on, the margin is 0.1. A claimed best class drops the row, as a
 *    `DUPLICATE` when it is the row's clear match (the row may be an older
 *    version of a class another row names) and as `AMBIGUOUS` otherwise; the
 *    row is never redirected to the runner-up. A row whose site has any class
 *    is resolved here or dropped.
 *    Step 3 decides every row against step 2's claims only, so row order does
 *    not matter. Example: a list holds rows for two older versions of a class
 *    and the build has a third. No row is exact, and if both rows rank that
 *    class first within the margin of each other, neither takes it: the rows
 *    alone cannot tell one class from two.
 * 4. Outer, only for a row whose site has no class: if exactly one class has
 *    the row's outer class and host digest, no earlier step claimed it, and no
 *    other row of the list has that outer class and host digest, the row takes
 *    it (`OUTER`).
 * 5. Anything else is `UNMATCHED`.
 * `EXACT_ONLY` stops after step 2, for lists where a wrong class would move
 * a class the app does load into the dex files for rarely used classes, or
 * keep in place one that should move, such as a dead-class list and its
 * blocklist.
 */
enum class Match : uint8_t {
  EXACT,
  SITE,
  SKETCH,
  OUTER,
  DUPLICATE,
  AMBIGUOUS,
  UNMATCHED,
};

enum class ResolveMode : uint8_t { ALL_STEPS, EXACT_ONLY };

struct Resolution {
  // Sorted by input class name, ties by name in the dex (`Index`); empty unless
  // `match` is EXACT, SITE, SKETCH or OUTER.
  std::vector<const DexClass*> classes;
  Match match{Match::UNMATCHED};
};

class Index;

// Resolves the distinct stable-name rows of one list (each in descriptor
// form; a row `parse_descriptor` rejects is UNMATCHED).
std::map<std::string, Resolution> resolve(const std::vector<std::string>& rows,
                                          const Index& index,
                                          ResolveMode mode);

// Stable names of one build's input classes, indexed for the resolver.
// `sketch_items` has an entry for every class of `names` (`compute_all`).
// `names` must outlive the index and stay unchanged. The index also points into
// itself, so it cannot be copied or moved. Only `resolve` reads it. Its
// constructor sorts classes by deobfuscated name, ties by dex name, so build it
// before any pass renames a class.
class Index {
 public:
  Index(const UnorderedMap<const DexClass*, StableName>& names,
        const UnorderedMap<const DexClass*, uint32_t>& sketch_items);
  // The index points into `names`: a temporary would dangle.
  Index(UnorderedMap<const DexClass*, StableName>&&,
        const UnorderedMap<const DexClass*, uint32_t>&) = delete;
  Index(const Index&) = delete;
  Index& operator=(const Index&) = delete;

 private:
  friend std::map<std::string, Resolution> resolve(
      const std::vector<std::string>& rows,
      const Index& index,
      ResolveMode mode);

  struct Entry {
    const DexClass* cls;
    const StableName* stable_name;
    uint32_t sketch_items;
  };

  // Owns the entries the maps below point to.
  std::vector<Entry> m_entries;
  // Entries by (prefix, body), (prefix, kind, site) and (outer class, host),
  // each sorted by input class name.
  std::map<std::pair<std::string, uint64_t>, std::vector<const Entry*>>
      m_by_body;
  std::map<std::tuple<std::string, Kind, uint32_t>, std::vector<const Entry*>>
      m_by_site;
  std::map<std::pair<std::string, uint64_t>, std::vector<const Entry*>>
      m_by_host;
};

// The outer-class key the outer step matches on: the prefix up to the first `$`
// after the simple name's first character (`com/x/Feed$bind` -> `com/x/Feed`; a
// package may contain `$`).
std::string_view outer_class(std::string_view prefix);

// Whether `text` contains `#` followed by exactly 86 lowercase base32
// characters and then no further base32 character: a scan, not validation, that
// finds every name `StableName::parse_descriptor` accepts. A comment line
// (`# generated`) has none. A hit alone does not establish that the text is a
// valid stable name: list readers take a row as one only when
// `ConfigFiles::is_stable_name_row` accepts it, and the preliminary config scan
// uses a hit only to decide whether to compute names.
bool text_contains_stable_name(std::string_view text);

// What a list's stable-name rows came to, for its reader's metrics. `rows`
// counts every stable-name line of the list; `distinct` and the step counts
// (`exact` to `unmatched`, which add up to `distinct`) count each distinct row
// once.
struct ResolutionCounts {
  size_t rows{0};
  size_t distinct{0};
  size_t exact{0};
  size_t site{0};
  size_t sketch{0};
  size_t outer{0};
  size_t duplicate{0};
  size_t ambiguous{0};
  size_t unmatched{0};
  // Distinct rows resolved to more than one class (twins).
  size_t shared{0};
  // Count already-merged matches once per class per distinct row. Two merged
  // twins on one row count 2; one merged class on two distinct rows also
  // counts 2.
  size_t merged{0};

  void count(const std::map<std::string, Resolution>& resolutions);
  std::vector<std::pair<std::string, size_t>> items() const;
};

/*
 * Records that `member` was merged into `survivor` and removed, so callers
 * can look up the classes a survivor absorbed (for their stable names, or to
 * check their names against a blocklist). Called by `ModelMerger` (class,
 * anonymous class and intra-dex class merging) and `VerticalMergingPass`
 * (both directions); a class `ModelMerger` keeps for its static members still
 * exists and is not recorded. `SingleImplPass` and
 * `KotlinLambdaDeduplicationPass` record nothing: the first removes an
 * interface whose loads its implementation's loads already cover, and the
 * second removes no class, it only redirects references to one of several
 * identical lambdas. Merges carry over: if A merges into B and B into C, C's
 * members are A and B, also when B is a class Redex created. `member` must
 * not be recorded twice, and `survivor` must exist and not be merged itself.
 * Thread-safe; each `RedexContext` keeps its own record while it lives, and
 * `g_redex` selects it.
 */
void record_merge(const DexType* survivor, const DexClass* member);

// The classes `survivor` absorbed, ordered by `compare_dexclasses`; empty if
// none.
std::vector<const DexClass*> merged_members(const DexType* survivor);

// Return the current survivor for a recorded merge, or nullptr if this
// context has no record for `member`. After A merges into B and B into C,
// `merger_of(A)` returns C.
const DexType* merger_of(const DexClass* member);

// Changes whenever the current name of a class can change within one
// `RedexContext`: with every `record_merge` and every type rename
// (`RedexContext::set_type_name`). A reader that caches classes' current names
// rebuilds the cache when this value changes.
uint64_t naming_epoch();

/*
 * The lines of `redex-stable-class-keys.txt` for the output `scope`:
 * (output class, value) pairs sorted by class; the class is a deobfuscated
 * descriptor. `names` and `input_classes` describe the input
 * (`ConfigFiles::compute_stable_names`).
 * - A class's first value is its own: its stable name (`Lcom/x/Feed#...;`),
 *   else its descriptor if it is an input class without an ordinal whose
 *   input name no other input class has, else `-`. So `-` says that the class
 *   has no identifiable input value, not that Redex created it.
 * - Later values are the distinct identifiable values of the input classes
 *   it absorbed (`record_merge`), other than its own, in UTF-8 order, never
 *   `-`.
 * - A class without an ordinal gets lines only if at least one absorbed
 *   input class has an identifiable value.
 * Names that several output classes share get no lines: a join by name
 * cannot tell them apart. Nor does a name without an ordinal that parses as
 * a stable name (a Kotlin class named `Feed#` and 86 base32 characters), as
 * an absorbed class or as a survivor, so every value
 * `StableName::parse_descriptor` accepts is a stable name. Names keep the
 * bytes Redex holds them in (from a dex, modified UTF-8); `write_key_file`
 * writes them in UTF-8.
 */
std::vector<std::pair<std::string, std::string>> key_file_lines(
    const Scope& scope,
    const UnorderedMap<const DexClass*, StableName>& names,
    const UnorderedSet<const DexClass*>& input_classes);

/*
 * Writes `lines` as `<class>\t<value>\n` in standard UTF-8, for Python and Hive
 * readers, sorted by the class's UTF-8 bytes (lines of one class keep their
 * order). Names held in modified UTF-8 are transcoded
 * (`L\xed\xa0\x81\xed\xb0\x80$1;` becomes `L\xf0\x90\x90\x80$1;`,
 * `mutf8_to_utf8`); ASCII, including every stable-name suffix, is unchanged. To
 * join with a modified-UTF-8 file such as `redex-class-id-map.txt`, decode each
 * file in its own encoding.
 */
void write_key_file(
    std::ostream& out,
    const std::vector<std::pair<std::string, std::string>>& lines);

} // namespace stable_class_key
