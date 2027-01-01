/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "StableClassKey.h"

#include <algorithm>
#include <limits>
#include <memory>
#include <mutex>
#include <ostream>
#include <utility>

#include "ConcurrentContainers.h"
#include "DexAccess.h"
#include "DexAnnotation.h"
#include "DexCallSite.h"
#include "DexClass.h"
#include "DexEncoding.h"
#include "DexInstruction.h"
#include "DexMethodHandle.h"
#include "DexUtil.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IROpcode.h"
#include "MethodUtil.h"
#include "RedexContext.h"
#include "Resolver.h"
#include "Show.h"
#include "StableHash.h"
#include "TypeUtil.h"
#include "Walkers.h"

namespace stable_class_key {

static_assert(BODY_WIDTH == stable_hash::base32_width(64));
static_assert(SITE_WIDTH == stable_hash::base32_width(32));
static_assert(HOST_WIDTH == stable_hash::base32_width(64));
static_assert(SKETCH_WIDTH ==
              stable_hash::base32_width(SKETCH_SLOTS * SKETCH_SLOT_BITS));

namespace {

bool is_digit(char c) { return c >= '0' && c <= '9'; }

bool is_ordinal_segment(std::string_view seg) {
  if (seg.empty()) {
    return false;
  }
  if (is_digit(seg.front())) {
    return true;
  }
  return is_digit(seg.back()) &&
         (seg.find("ExternalSynthetic") != std::string_view::npos ||
          seg.find("InternalSynthetic") != std::string_view::npos);
}

// `name` without its trailing digits, or nullopt when it has none.
std::optional<std::string_view> without_trailing_digits(std::string_view name) {
  size_t end = name.size();
  while (end > 0 && is_digit(name[end - 1])) {
    --end;
  }
  if (end == name.size()) {
    return std::nullopt;
  }
  return name.substr(0, end);
}

bool is_lambda_body_head(std::string_view head) {
  return head.size() >= 8 && head.starts_with("lambda$") && head.ends_with('$');
}

// `lambda$f$N`, `...$lambda$N`, `...$lambda-N` or `access$N`: the name up to
// the ordinal.
std::optional<std::string_view> numbered_member_head(std::string_view name) {
  auto head = without_trailing_digits(name);
  if (!head) {
    return std::nullopt;
  }
  if (is_lambda_body_head(*head) || head->ends_with("$lambda$") ||
      head->ends_with("$lambda-") || *head == "access$") {
    return head;
  }
  return std::nullopt;
}

// Strips a trailing `$<owner>` (with `/` spelled `-`) when what is left is
// still a numbered member. D8 appends the internal name of the member's class
// to a lambda body it makes accessible (`lambda$bind$0$com-x-Feed$Inner`);
// kotlinc appends a multifile part's simple name
// (`NavDisplay$lambda$22$NavDisplayKt__NavDisplayKt`). In the class `Feed$1`,
// `lambda$Feed$1` is the first lambda of the method `Feed`, so its `$Feed$1` is
// not stripped.
std::string_view without_owner_suffix(std::string_view name,
                                      std::string_view owner) {
  if (owner.empty() || name.size() <= owner.size() + 1) {
    return name;
  }
  auto suffix = name.substr(name.size() - owner.size());
  if (name[name.size() - owner.size() - 1] != '$') {
    return name;
  }
  for (size_t i = 0; i < owner.size(); ++i) {
    char expected = owner[i] == '/' ? '-' : owner[i];
    if (suffix[i] != expected) {
      return name;
    }
  }
  auto stripped = name.substr(0, name.size() - owner.size() - 1);
  return numbered_member_head(stripped) ? stripped : name;
}

// Returns the normalized name of a numbered member, given `head`, its name up
// to its last ordinal (`numbered_member_head`). That ordinal becomes `#`. A
// kotlinc lambda nested in another is named after the outer lambda's method
// (`f$lambda$2$lambda$1`). The outer ordinal counts lambdas too, so it also
// becomes `#`, at any depth: `f$lambda$#$lambda$#`.
std::string normalized_numbered_member(std::string_view head) {
  for (std::string_view nested : {"$lambda$", "$lambda-"}) {
    if (!head.ends_with(nested)) {
      continue;
    }
    auto outer = head.substr(0, head.size() - nested.size());
    if (auto outer_head = numbered_member_head(outer)) {
      return normalized_numbered_member(*outer_head) + std::string(nested) +
             "#";
    }
  }
  return std::string(head) + "#";
}

constexpr std::string_view R8_LAMBDA = "$r8$lambda$";

// Single-`$` suffixes that kotlinc and javac write for other reasons than a
// module name.
constexpr std::array<std::string_view, 7> MODULE_NAME_EXCLUSIONS = {
    "default", "annotations", "delegate", "p", "cp", "impl", "jd"};

// kotlinc appends these suffixes to the member's JVM name. `$default` marks a
// default-argument wrapper; `$annotations` carries a property's annotations.
constexpr std::array<std::string_view, 2> KOTLIN_MEMBER_HELPERS = {
    "$default", "$annotations"};

// Kotlin's function interfaces: `Function` or `SuspendFunction` followed by
// digits (`Function0`, `SuspendFunction1`) or by the literal `N` (`FunctionN`).
bool is_kotlin_function_interface(std::string_view simple) {
  if (simple.starts_with("Suspend")) {
    simple.remove_prefix(7);
  }
  if (!simple.starts_with("Function")) {
    return false;
  }
  simple.remove_prefix(8);
  if (simple == "N") {
    return true;
  }
  return !simple.empty() && std::all_of(simple.begin(), simple.end(), is_digit);
}

// The deobfuscated name, else the name in the dex.
std::string_view deobfuscated_name(const DexClass* cls) {
  std::string_view name = cls->get_deobfuscated_name_or_empty();
  return name.empty() ? cls->get_name()->str() : name;
}

std::string_view type_name(const DexType* type) {
  const auto* cls = type_class(type);
  return cls != nullptr ? deobfuscated_name(cls) : type->str();
}

// The internal name of `type` as `type_name` spells it, without `L` and `;`.
std::string_view internal_name(const DexType* type) {
  auto name = type_name(type);
  if (name.size() >= 2 && name.front() == 'L' && name.back() == ';') {
    return name.substr(1, name.size() - 2);
  }
  return name;
}

// The internal name of `type` in the dex, without `L` and `;`.
std::string_view dex_internal_name(const DexType* type) {
  auto name = type->str();
  if (name.size() >= 2 && name.front() == 'L' && name.back() == ';') {
    return name.substr(1, name.size() - 2);
  }
  return name;
}

template <typename Ref, typename Def>
const Def* definition_of(const Ref* ref, const Def* resolved) {
  return resolved != nullptr ? resolved : ref->as_def();
}

// The simple name the input gives a method or field: from the deobfuscated
// name of its definition `def` (a ProGuard map's spelling, the dex's name
// without one), else the reference's own name.
template <typename Ref, typename Def>
std::string input_member_name(const Ref* ref, const Def* def) {
  return def != nullptr ? def->get_simple_deobfuscated_name() : ref->str_copy();
}

// The trailing owner spelling to strip from D8's `lambda$f$N$<owner>` or
// kotlinc's multifile `f$lambda$N$<part>`, or empty if none applies. D8 and
// kotlinc may run before or after obfuscation, so try the owner's dex and
// deobfuscated names, each whole and simple. Keep only spellings that leave a
// numbered name, and take the longest: for `p/Host$1$a` (`a` in the dex),
// `lambda$f$0$p-Host$1$a` loses `$p-Host$1$a`, not just `$a`.
std::string_view owner_suffix_spelling(std::string_view name,
                                       const DexType* owner) {
  std::string_view best;
  auto simple = [](std::string_view internal) {
    auto slash = internal.rfind('/');
    return slash == std::string_view::npos ? internal
                                           : internal.substr(slash + 1);
  };
  auto dex = dex_internal_name(owner);
  auto input = internal_name(owner);
  for (auto spelling : {dex, input, simple(dex), simple(input)}) {
    auto stripped = without_owner_suffix(name, spelling);
    if (spelling.size() > best.size() && stripped.size() < name.size() &&
        numbered_member_head(stripped)) {
      best = spelling;
    }
  }
  return best;
}

// Whether `helper`, the prototype of kotlinc's static `<member>$default`,
// belongs to the method `m`: its arguments are `m`'s receiver (for an
// instance method), `m`'s arguments, one or more `int` masks and the
// `Object` marker, and it returns what `m` returns.
bool is_default_helper_of(const DexProto* helper, const DexMethod* m) {
  if (helper->get_rtype() != m->get_proto()->get_rtype()) {
    return false;
  }
  std::vector<const DexType*> expected;
  if (!is_static(m)) {
    expected.push_back(m->get_class());
  }
  for (const auto* arg : *m->get_proto()->get_args()) {
    expected.push_back(arg);
  }
  const auto& args = *helper->get_args();
  if (args.size() < expected.size() + 2 ||
      args.at(args.size() - 1) != type::java_lang_Object()) {
    return false;
  }
  for (size_t i = 0; i < args.size() - 1; ++i) {
    if (i < expected.size() ? args.at(i) != expected[i]
                            : args.at(i) != type::_int()) {
      return false;
    }
  }
  return true;
}

// Whether the declaration behind kotlinc's helper `<member><suffix>` is static
// or instance. For `$default`, only methods of `owner` named `member` whose
// prototype `helper` forwards match (`is_default_helper_of`); for
// `$annotations`, every method of `owner` named `member` matches. Unknown when
// none match, or when the matches differ in kind, as for the `$annotations` of
// an `internal` member `f$core(I)` next to a lifted local `f$core(String)`.
MethodKind helper_member_kind(const DexType* owner,
                              std::string_view member,
                              std::string_view suffix,
                              const DexProto* helper) {
  const auto* cls = type_class(owner);
  if (cls == nullptr) {
    return MethodKind::UNKNOWN;
  }
  std::optional<MethodKind> kind;
  for (const auto* m : cls->get_all_methods()) {
    if (m->get_simple_deobfuscated_name() != member ||
        (suffix == "$default" && !is_default_helper_of(helper, m))) {
      continue;
    }
    auto k = is_static(m) ? MethodKind::STATIC : MethodKind::INSTANCE;
    if (kind && *kind != k) {
      return MethodKind::UNKNOWN;
    }
    kind = k;
  }
  return kind.value_or(MethodKind::UNKNOWN);
}

// For an ordinary invoke without a resolved definition, infer static or
// instance use from the opcode. `invoke-polymorphic` supplies no fallback kind.
// Method handles use their own kind.
MethodKind kind_of_invoke(IROpcode op) {
  return opcode::is_invoke_static(op) ? MethodKind::STATIC
                                      : MethodKind::INSTANCE;
}

// The normalized name (`normalize_member_name`) of a method, given its
// reference and its definition (`definition_of`): the one place that spells
// member names for declarations, references and `EnclosingMethod`. The
// definition says whether the method is static; without one, `use` says it,
// which may be unknown.
std::string normalized_method_name(const DexMethodRef* ref,
                                   const DexMethod* def,
                                   MethodKind use = MethodKind::UNKNOWN) {
  auto name = input_member_name(ref, def);
  const auto* owner = def != nullptr ? def->get_class() : ref->get_class();
  auto own = def == nullptr   ? use
             : is_static(def) ? MethodKind::STATIC
                              : MethodKind::INSTANCE;
  return normalize_member_name(
      name, owner_suffix_spelling(name, owner), [&](std::string_view n) {
        if (n == name) {
          return own;
        }
        // A helper `<n><suffix>`: its declaration decides whether the module
        // suffix is replaced.
        return helper_member_kind(owner, n,
                                  std::string_view(name).substr(n.size()),
                                  ref->get_proto());
      });
}

// Whether a method is a numbered synthetic member, judged by its input name and
// the class of `def` when given, else of `ref`.
bool is_numbered_method(const DexMethodRef* ref, const DexMethod* def) {
  auto name = input_member_name(ref, def);
  const auto* owner = def != nullptr ? def->get_class() : ref->get_class();
  return is_numbered_synthetic_member(name, owner_suffix_spelling(name, owner));
}

// A string by its length and its bytes, so that no string reads as a sequence
// of other rendered items.
std::string quoted(const DexString* s) {
  return std::to_string(s->size()) + ":" + s->str_copy();
}

std::string simple_name(std::string_view internal) {
  auto slash = internal.rfind('/');
  return std::string(
      slash == std::string_view::npos ? internal : internal.substr(slash + 1));
}

// Facts about a class that decide what its rendering leaves out.
struct ClassFacts {
  // Has a method with code that is neither a constructor nor a static
  // initializer.
  bool behavioral{false};
};

void assert_linear(const IRCode* code, const DexClass* cls) {
  always_assert_log(!code->cfg_built(),
                    "Stable names are rendered from linear code: %s",
                    SHOW(cls));
}

ClassFacts compute_facts(const DexClass* cls) {
  ClassFacts facts;
  for (const auto* method : cls->get_all_methods()) {
    const auto* code = method->get_code();
    if (code == nullptr) {
      continue;
    }
    assert_linear(code, cls);
    if (!method::is_any_init(method)) {
      facts.behavioral = true;
    }
  }
  return facts;
}

} // namespace

std::optional<std::string_view> ordinal_prefix(std::string_view descriptor) {
  if (descriptor.size() < 3 || descriptor.front() != 'L' ||
      descriptor.back() != ';') {
    return std::nullopt;
  }
  auto name = descriptor.substr(1, descriptor.size() - 2);
  // A stable name's suffix is not part of the class name.
  name = name.substr(0, name.find(SEPARATOR));
  auto slash = name.rfind('/');
  size_t simple = slash == std::string_view::npos ? 0 : slash + 1;
  // The first segment of the simple name starts at `simple`, even when it
  // starts with `$`.
  auto pos = name.find('$', simple + 1);
  while (pos != std::string_view::npos) {
    auto next = name.find('$', pos + 1);
    auto seg = name.substr(pos + 1, next == std::string_view::npos
                                        ? std::string_view::npos
                                        : next - pos - 1);
    if (is_ordinal_segment(seg)) {
      return name.substr(0, pos);
    }
    pos = next;
  }
  return std::nullopt;
}

std::string normalize_member_name(std::string_view name,
                                  std::string_view owner,
                                  const MethodKindOf& kind_of) {
  if (auto head = numbered_member_head(without_owner_suffix(name, owner))) {
    return normalized_numbered_member(*head);
  }
  if (name.starts_with(R8_LAMBDA)) {
    return std::string(R8_LAMBDA) + "#";
  }
  // A helper of an `internal` member keeps the member's module suffix before
  // its own (`draw$ui_graphics$default`), so the member's kind, not the
  // helper's, decides whether that suffix is replaced.
  auto base = name;
  std::string_view tail;
  for (auto helper : KOTLIN_MEMBER_HELPERS) {
    if (name.size() > helper.size() && name.ends_with(helper)) {
      base = name.substr(0, name.size() - helper.size());
      tail = helper;
      break;
    }
  }
  auto dollar = base.find('$');
  if (dollar != std::string_view::npos && dollar > 0 &&
      std::count(base.begin(), base.end(), '$') == 1 &&
      !base.starts_with("access$") && !base.starts_with("lambda$") && kind_of &&
      kind_of(base) == MethodKind::INSTANCE) {
    auto module = base.substr(dollar + 1);
    if (!module.empty() &&
        !std::all_of(module.begin(), module.end(), is_digit) &&
        std::find(MODULE_NAME_EXCLUSIONS.begin(), MODULE_NAME_EXCLUSIONS.end(),
                  module) == MODULE_NAME_EXCLUSIONS.end()) {
      return std::string(base.substr(0, dollar)) + "$MOD" + std::string(tail);
    }
  }
  return std::string(name);
}

bool is_numbered_synthetic_member(std::string_view name,
                                  std::string_view owner) {
  return numbered_member_head(without_owner_suffix(name, owner)) ||
         name.starts_with(R8_LAMBDA);
}

std::string StableName::str() const {
  std::string out;
  out.reserve(prefix.size() + 1 + SUFFIX_WIDTH);
  out.append(prefix);
  out.push_back(SEPARATOR);
  stable_hash::append_base32<64>(out, body);
  out.push_back(static_cast<char>(kind));
  stable_hash::append_base32<32>(out, site);
  stable_hash::append_base32<64>(out, host);
  stable_hash::FixedBits<SKETCH_SLOTS * SKETCH_SLOT_BITS> bits{};
  for (size_t j = 0; j < SKETCH_SLOTS; ++j) {
    // Slot 0 is the most significant byte.
    size_t word = j / 8;
    size_t shift = 8 * (7 - j % 8);
    bits[word] |= static_cast<uint64_t>(sketch[j]) << shift;
  }
  stable_hash::append_base32<SKETCH_SLOTS * SKETCH_SLOT_BITS>(out, bits);
  return out;
}

std::string StableName::descriptor() const { return "L" + str() + ";"; }

namespace {

// Whether `prefix` can start the internal name of a class Redex holds:
// non-empty `/`-separated segments, none containing a character the JVM forbids
// in a name (`.`, `;`, `[`) or one at which Redex's ProGuard map reader ends a
// name (`(`, `)`, `:`, `,`, space, newline, NUL). Any other character can
// occur: a ProGuard map can spell `!` in a Kotlin class named `Feed!` with
// backticks. Non-ASCII bytes are accepted as they are.
bool is_class_name_prefix(std::string_view prefix) {
  constexpr std::string_view FORBIDDEN{".;[():, \n\0", 10};
  bool segment_start = true;
  for (char c : prefix) {
    if (c == '/') {
      if (segment_start) {
        return false;
      }
      segment_start = true;
      continue;
    }
    if (FORBIDDEN.find(c) != std::string_view::npos) {
      return false;
    }
    segment_start = false;
  }
  return !segment_start;
}

} // namespace

std::optional<StableName> StableName::parse_descriptor(std::string_view text) {
  if (text.size() < 2 || text.front() != 'L' || text.back() != ';') {
    return std::nullopt;
  }
  text = text.substr(1, text.size() - 2);
  auto sep = text.find(SEPARATOR);
  if (sep == std::string_view::npos ||
      !is_class_name_prefix(text.substr(0, sep)) ||
      text.size() - sep - 1 != SUFFIX_WIDTH) {
    return std::nullopt;
  }
  StableName name;
  name.prefix = std::string(text.substr(0, sep));
  auto rest = text.substr(sep + 1);
  auto body = stable_hash::parse_base32<64>(rest.substr(0, BODY_WIDTH));
  rest.remove_prefix(BODY_WIDTH);
  char kind = rest.front();
  rest.remove_prefix(KIND_WIDTH);
  auto site = stable_hash::parse_base32<32>(rest.substr(0, SITE_WIDTH));
  rest.remove_prefix(SITE_WIDTH);
  auto host = stable_hash::parse_base32<64>(rest.substr(0, HOST_WIDTH));
  rest.remove_prefix(HOST_WIDTH);
  auto sketch =
      stable_hash::parse_base32<SKETCH_SLOTS * SKETCH_SLOT_BITS>(rest);
  if (!body || !site || !host || !sketch) {
    return std::nullopt;
  }
  switch (kind) {
  case 'd':
  case 'k':
  case 'a':
  case 'o':
    name.kind = static_cast<Kind>(kind);
    break;
  default:
    return std::nullopt;
  }
  name.body = (*body)[0];
  name.site = static_cast<uint32_t>((*site)[0]);
  name.host = (*host)[0];
  for (size_t j = 0; j < SKETCH_SLOTS; ++j) {
    name.sketch[j] =
        static_cast<uint8_t>((*sketch)[j / 8] >> (8 * (7 - j % 8)));
  }
  return name;
}

double StableName::similarity(const StableName& other) const {
  size_t equal = 0;
  for (size_t j = 0; j < SKETCH_SLOTS; ++j) {
    equal += sketch[j] == other.sketch[j] ? 1 : 0;
  }
  return static_cast<double>(equal) / SKETCH_SLOTS;
}

// The body digest (base32) of each numbered synthetic member that has code,
// keyed by its definition.
using MemberDigests = InsertOnlyConcurrentMap<const DexMethod*, std::string>;

// What a `$EnumSwitchMapping$N` array holds: the enum whose ordinals index it,
// and the `when` case each constant (by its input name) maps to, sorted by
// constant name.
struct SwitchMapping {
  const DexType* enum_type{nullptr};
  std::vector<std::pair<std::string, int64_t>> cases;
};

using SwitchMappings = InsertOnlyConcurrentMap<const DexField*, SwitchMapping>;

namespace {

bool is_switch_mapping_field(const DexField* f) {
  constexpr std::string_view PREFIX = "$EnumSwitchMapping$";
  auto name = f->get_simple_deobfuscated_name();
  return name.size() > PREFIX.size() && name.starts_with(PREFIX) &&
         std::all_of(name.begin() + PREFIX.size(), name.end(), is_digit);
}

/*
 * Read switch tables by content so that kotlinc can renumber their fields
 * without changing a reader's stable name. Accept the entire static initializer
 * or record no tables. Each table has this form:
 *
 *   int[] a = new int[Color.values().length];
 *   try { a[Color.RED.ordinal()] = 1; }
 *   catch (NoSuchFieldError e) {}
 *   ...
 *   $EnumSwitchMapping$0 = a;
 *
 * and then `return`, as linear code (`Code`). Each store's `sget-object` has
 * its own handler that catches only `NoSuchFieldError` (it may also cover the
 * rest of that store). The normal path continues at the next store (or the
 * field's `sput-object`) by falling through or by a `goto` over the handler.
 * The handler may first take the exception with `move-exception` into a
 * register other than the array; it then falls through or jumps to that same
 * next instruction. D8 places it after the store or after the `return`. Reject
 * other control flow, extra instructions, duplicate writes to a constant in one
 * table or to a table field, and stores that use the wrong registers. Also
 * reject a handler that catches another exception or resumes elsewhere. Field
 * numbers depend on the order of `when`s over different enums in a file, not on
 * the table's contents.
 */
class WhenMappingsReader {
 public:
  // `ops`: the initializer's instructions without parameter loads; the maps
  // below use positions in `ops`.
  struct Code {
    std::vector<const IRInstruction*> ops;
    // The index each `goto` jumps to.
    UnorderedMap<size_t, size_t> goto_target;
    // `handler[i]`: the first catch entry of the try region covering `ops[i]`,
    // or nullptr.
    std::vector<const MethodItemEntry*> handler;
    // The index each catch entry's handler starts at.
    UnorderedMap<const MethodItemEntry*, size_t> handler_start;
  };

  WhenMappingsReader(const DexClass* cls, Code code)
      : m_cls(cls),
        m_code(std::move(code)),
        m_consumed(m_code.ops.size(), false) {}

  std::optional<std::vector<std::pair<const DexField*, SwitchMapping>>> read() {
    std::vector<std::pair<const DexField*, SwitchMapping>> tables;
    UnorderedSet<const DexField*> fields;
    while (m_at < m_code.ops.size() &&
           m_code.ops[m_at]->opcode() != OPCODE_RETURN_VOID) {
      auto table = read_table();
      if (!table || !fields.insert(table->first).second) {
        return std::nullopt;
      }
      tables.push_back(std::move(*table));
    }
    if (take(OPCODE_RETURN_VOID) == nullptr || tables.empty() ||
        std::find(m_consumed.begin(), m_consumed.end(), false) !=
            m_consumed.end()) {
      return std::nullopt;
    }
    return tables;
  }

 private:
  // The instruction at `index` when it has opcode `op`, is not consumed yet
  // and no try region covers it; it is then consumed.
  const IRInstruction* consume(size_t index, IROpcode op) {
    if (index >= m_code.ops.size() || m_consumed[index] ||
        m_code.ops[index]->opcode() != op || m_code.handler[index] != nullptr) {
      return nullptr;
    }
    m_consumed[index] = true;
    return m_code.ops[index];
  }

  const IRInstruction* take(IROpcode op) {
    const auto* insn = consume(m_at, op);
    if (insn != nullptr) {
      ++m_at;
    }
    return insn;
  }

  // Whether control from `index` reaches `next`: it is `next`, or it is a
  // `goto` to `next`, which is then consumed.
  bool continues_at(size_t index, size_t next) {
    if (index == next) {
      return true;
    }
    if (consume(index, OPCODE_GOTO) == nullptr) {
      return false;
    }
    auto it = m_code.goto_target.find(index);
    return it != m_code.goto_target.end() && it->second == next;
  }

  // `values = E.values(); n = values.length; a = new int[n];`
  std::optional<std::pair<reg_t, const DexType*>> read_allocation() {
    const auto* values = take(OPCODE_INVOKE_STATIC);
    const auto* values_result = take(OPCODE_MOVE_RESULT_OBJECT);
    const auto* length = take(OPCODE_ARRAY_LENGTH);
    const auto* length_result = take(IOPCODE_MOVE_RESULT_PSEUDO);
    const auto* array = take(OPCODE_NEW_ARRAY);
    const auto* array_result = take(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT);
    if (values == nullptr || values_result == nullptr || length == nullptr ||
        length_result == nullptr || array == nullptr ||
        array_result == nullptr) {
      return std::nullopt;
    }
    auto* m = values->get_method();
    const auto* e = m->get_class();
    // By its input name: in an input obfuscated before Redex, `values` can
    // be `a`.
    const auto* def = definition_of(m, resolve_method(m, MethodSearch::Static));
    if (input_member_name(m, def) != "values" ||
        !m->get_proto()->get_args()->empty() ||
        type::get_array_component_type(m->get_proto()->get_rtype()) != e ||
        length->src(0) != values_result->dest() ||
        array->src(0) != length_result->dest() ||
        type::get_array_component_type(array->get_type()) != type::_int()) {
      return std::nullopt;
    }
    return std::make_pair(array_result->dest(), e);
  }

  // `a[E.K.ordinal()] = case;`, its handler, and the optional jump past the
  // handler.
  std::optional<std::pair<std::string, int64_t>> read_store(reg_t array,
                                                            const DexType* e) {
    // The `sget-object` throws `NoSuchFieldError` when the enum lacks the
    // constant; the store's other instructions may share its handler.
    constexpr size_t STORE_SIZE = 6;
    const auto* catches = m_code.handler[m_at];
    if (catches == nullptr || catches->centry->next != nullptr ||
        catches->centry->catch_type !=
            DexType::get_type("Ljava/lang/NoSuchFieldError;")) {
      return std::nullopt;
    }
    for (size_t i = m_at; i < std::min(m_at + STORE_SIZE, m_code.ops.size());
         ++i) {
      if (m_code.handler[i] == catches) {
        m_code.handler[i] = nullptr;
      }
    }
    const auto* get = take(OPCODE_SGET_OBJECT);
    const auto* get_result = take(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT);
    const auto* ordinal = take(OPCODE_INVOKE_VIRTUAL);
    const auto* ordinal_result = take(OPCODE_MOVE_RESULT);
    const auto* kase = take(OPCODE_CONST);
    const auto* store = take(OPCODE_APUT);
    if (get == nullptr || get_result == nullptr || ordinal == nullptr ||
        ordinal_result == nullptr || kase == nullptr || store == nullptr) {
      return std::nullopt;
    }
    const auto* constant = get->get_field();
    const auto* m = ordinal->get_method();
    // Keep the array and its index alive until the store. If loading case k
    // overwrites the index, the instruction writes a[k] = k.
    if (constant->get_class() != e || constant->get_type() != e ||
        m->get_name()->str() != "ordinal" ||
        !m->get_proto()->get_args()->empty() ||
        m->get_proto()->get_rtype() != type::_int() ||
        ordinal->src(0) != get_result->dest() ||
        store->src(0) != kase->dest() || store->src(1) != array ||
        store->src(2) != ordinal_result->dest() ||
        get_result->dest() == array || ordinal_result->dest() == array ||
        kase->dest() == array || kase->dest() == ordinal_result->dest()) {
      return std::nullopt;
    }
    // The normal path: on to the next store, or over a handler placed here.
    size_t next = m_at;
    if (m_at < m_code.ops.size() && m_code.ops[m_at]->opcode() == OPCODE_GOTO) {
      auto it = m_code.goto_target.find(m_at);
      if (it == m_code.goto_target.end() || it->second <= m_at ||
          consume(m_at, OPCODE_GOTO) == nullptr) {
        return std::nullopt;
      }
      next = it->second;
    }
    // The handler: an optional `move-exception` into a register other than the
    // array, then on to the next store.
    auto start = m_code.handler_start.find(catches);
    if (start == m_code.handler_start.end()) {
      return std::nullopt;
    }
    auto index = start->second;
    if (const auto* exception = consume(index, OPCODE_MOVE_EXCEPTION)) {
      if (exception->dest() == array) {
        return std::nullopt;
      }
      ++index;
    }
    if (!continues_at(index, next)) {
      return std::nullopt;
    }
    m_at = next;
    const auto* def = resolve_field(constant, FieldSearch::Static);
    return std::make_pair(input_member_name(constant, def),
                          kase->get_literal());
  }

  std::optional<std::pair<const DexField*, SwitchMapping>> read_table() {
    auto allocation = read_allocation();
    if (!allocation) {
      return std::nullopt;
    }
    auto [array, e] = *allocation;
    SwitchMapping mapping;
    mapping.enum_type = e;
    UnorderedSet<std::string> constants;
    while (m_at < m_code.ops.size() &&
           m_code.ops[m_at]->opcode() == OPCODE_SGET_OBJECT) {
      auto store = read_store(array, e);
      if (!store || !constants.insert(store->first).second) {
        return std::nullopt;
      }
      mapping.cases.push_back(std::move(*store));
    }
    const auto* put = take(OPCODE_SPUT_OBJECT);
    if (put == nullptr || put->src(0) != array) {
      return std::nullopt;
    }
    const auto* field = resolve_field(put->get_field(), FieldSearch::Static);
    if (field == nullptr || field->get_class() != m_cls->get_type() ||
        !is_switch_mapping_field(field)) {
      return std::nullopt;
    }
    std::sort(mapping.cases.begin(), mapping.cases.end());
    return std::make_pair(field, std::move(mapping));
  }

  const DexClass* m_cls;
  Code m_code;
  std::vector<bool> m_consumed;
  size_t m_at{0};
};

void collect_switch_mappings(const DexClass* cls, SwitchMappings* out) {
  const auto* clinit = cls->get_clinit();
  if (clinit == nullptr || clinit->get_code() == nullptr ||
      std::none_of(cls->get_sfields().begin(), cls->get_sfields().end(),
                   is_switch_mapping_field)) {
    return;
  }
  WhenMappingsReader::Code code;
  UnorderedMap<const IRInstruction*, size_t> index_of;
  // Goto sources and catch entries waiting for the next instruction.
  std::vector<const IRInstruction*> pending_targets;
  std::vector<const MethodItemEntry*> pending_catches;
  const MethodItemEntry* covering = nullptr;
  std::vector<std::pair<const IRInstruction*, size_t>> gotos;
  for (const auto& mie : *clinit->get_code()) {
    switch (mie.type) {
    case MFLOW_TARGET:
      if (mie.target->type != BRANCH_SIMPLE) {
        return;
      }
      pending_targets.push_back(mie.target->src->insn);
      break;
    case MFLOW_TRY:
      covering =
          mie.tentry->type == TRY_START ? mie.tentry->catch_start : nullptr;
      break;
    case MFLOW_CATCH:
      pending_catches.push_back(&mie);
      break;
    case MFLOW_OPCODE:
      if (opcode::is_a_load_param(mie.insn->opcode())) {
        break;
      }
      for (const auto* src : pending_targets) {
        gotos.emplace_back(src, code.ops.size());
      }
      pending_targets.clear();
      for (const auto* c : pending_catches) {
        code.handler_start.emplace(c, code.ops.size());
      }
      pending_catches.clear();
      index_of.emplace(mie.insn, code.ops.size());
      code.ops.push_back(mie.insn);
      code.handler.push_back(covering);
      break;
    default:
      break;
    }
  }
  for (const auto& [src, target] : gotos) {
    auto it = index_of.find(src);
    if (it == index_of.end()) {
      return;
    }
    code.goto_target.emplace(it->second, target);
  }
  auto tables = WhenMappingsReader(cls, std::move(code)).read();
  if (!tables) {
    return;
  }
  for (auto& [field, mapping] : *tables) {
    out->emplace(field, std::move(mapping));
  }
}

} // namespace

struct Renderer::Impl {
  InsertOnlyConcurrentMap<const DexClass*, ClassFacts> facts;
  SwitchMappings switch_mappings;
  // Second-round digests, whose renderings write numbered callees as their
  // first-round digests (`Renderer::Renderer`); class renderings use these.
  MemberDigests member_digests;

  const ClassFacts& facts_of(const DexClass* cls) const {
    const auto* found = facts.get(cls);
    always_assert_log(found != nullptr, "%s is not in the rendered scope",
                      SHOW(cls));
    return *found;
  }
};

namespace {

/*
 * Renders one class, or one member of it for a member digest. A reference to a
 * numbered synthetic member renders as its digest when `member_digests` holds
 * one for its definition, else as its normalized name.
 */
class ClassRenderer {
 public:
  ClassRenderer(const DexClass* cls,
                const SwitchMappings& switch_mappings,
                const MemberDigests* member_digests,
                std::vector<std::string>* tokens)
      : m_cls(cls),
        m_switch_mappings(&switch_mappings),
        m_member_digests(member_digests),
        m_tokens(tokens) {}

  // One `[` per array dimension, then the element type.
  std::string type(const DexType* t) const {
    auto rank = type::get_array_level(t);
    std::string out(rank, '[');
    // Null when the element type of an array type is not interned.
    const auto* element = type::get_element_type_if_array(t);
    // The class's own type and primitives start with `:` and a numbered type
    // with `NUM:`, which no simple name contains (neither dex nor a ProGuard
    // map lets a name contain `:`), so that no class's name reads as either.
    if (element == m_cls->get_type()) {
      return out + ":SELF";
    }
    auto name = element != nullptr ? type_name(element) : t->str().substr(rank);
    if (name.size() == 1) {
      auto keyword = java_names::primitive_desc_to_name(name.front());
      always_assert_log(keyword, "Not a primitive descriptor: %s", SHOW(t));
      return out + ":" + *keyword;
    }
    if (auto prefix = ordinal_prefix(name)) {
      return out + "NUM:" + simple_name(*prefix);
    }
    if (name.size() >= 2 && name.front() == 'L' && name.back() == ';') {
      return out + simple_name(name.substr(1, name.size() - 2));
    }
    return out.append(name);
  }

  std::string proto(const DexProto* p) const {
    std::string out = "(";
    for (const auto* arg : *p->get_args()) {
      out += type(arg);
      out += ",";
    }
    out += ")";
    out += type(p->get_rtype());
    return out;
  }

  // `resolved`: the definition the access resolves to, or nullptr. A field
  // reference that names the rendered class also carries the field's type.
  std::string field(const DexFieldRef* f, const DexField* resolved) const {
    auto out = "f:" + type(f->get_class()) + "." +
               field_name(f, definition_of(f, resolved));
    if (f->get_class() == m_cls->get_type()) {
      out += ":" + type(f->get_type());
    }
    return out;
  }

  // A field's rendered name (`def`: its definition, or nullptr). A
  // `$EnumSwitchMapping$N` field with a recorded `SwitchMapping` renders by its
  // content, as `$EnumSwitchMapping$#{<enum>:<constant>=<case>,...}`; any other
  // field by its input name.
  std::string field_name(const DexFieldRef* f, const DexField* def) const {
    const auto* mapping =
        def == nullptr ? nullptr : m_switch_mappings->get(def);
    if (mapping == nullptr) {
      return input_member_name(f, def);
    }
    std::string out = "$EnumSwitchMapping$#{" + type(mapping->enum_type) + ":";
    for (const auto& [constant, kase] : mapping->cases) {
      out += constant + "=" + std::to_string(kase) + ",";
    }
    return out + "}";
  }

  // `resolved`: the definition the reference resolves to, or nullptr; `use`:
  // how the reference is used (`normalized_method_name`). A method whose
  // definition has a digest in `m_member_digests` is named `L:` and that
  // digest, any other by its normalized name. A method reference that names the
  // rendered class also carries its prototype, even when a superclass declares
  // the method.
  std::string method(const DexMethodRef* m,
                     const DexMethod* resolved,
                     MethodKind use = MethodKind::UNKNOWN) const {
    const auto* def = definition_of(m, resolved);
    const auto* digest = m_member_digests == nullptr || def == nullptr
                             ? nullptr
                             : m_member_digests->get(def);
    auto out = "m:" + type(m->get_class()) + "." +
               (digest != nullptr ? "L:" + *digest
                                  : normalized_method_name(m, def, use));
    if (m->get_class() == m_cls->get_type()) {
      out += proto(m->get_proto());
    }
    return out;
  }

  std::string method_handle(const DexMethodHandle* h) const {
    auto kind = h->type();
    return "h:" + std::to_string(static_cast<int>(kind)) + ":" +
           (DexMethodHandle::isInvokeType(kind)
                ? method(h->methodref(),
                         resolve_method_handle(h, m_caller),
                         kind == METHOD_HANDLE_TYPE_INVOKE_STATIC
                             ? MethodKind::STATIC
                             : MethodKind::INSTANCE)
                : field(h->fieldref(), resolve_field_handle(h)));
  }

  std::string value(const DexEncodedValue* v) const {
    if (v == nullptr) {
      return "-";
    }
    switch (v->evtype()) {
    case DEVT_NULL:
      return "null";
    case DEVT_STRING:
      return "s:" +
             quoted(dynamic_cast<const DexEncodedValueString*>(v)->string());
    case DEVT_TYPE:
      return "t:" + type(dynamic_cast<const DexEncodedValueType*>(v)->type());
    case DEVT_FIELD:
    case DEVT_ENUM: {
      const auto* f = dynamic_cast<const DexEncodedValueField*>(v)->field();
      return field(f, resolve_field(f, FieldSearch::Any));
    }
    case DEVT_METHOD: {
      auto* m = dynamic_cast<const DexEncodedValueMethod*>(v)->method();
      return method(m, resolve_method(m, MethodSearch::Any));
    }
    case DEVT_METHOD_TYPE:
      return "p:" +
             proto(dynamic_cast<const DexEncodedValueMethodType*>(v)->proto());
    case DEVT_METHOD_HANDLE:
      return method_handle(
          dynamic_cast<const DexEncodedValueMethodHandle*>(v)->methodhandle());
    case DEVT_ARRAY: {
      std::string out = "[";
      for (const auto& e :
           *dynamic_cast<const DexEncodedValueArray*>(v)->evalues()) {
        out += value(e.get());
        out += ",";
      }
      return out + "]";
    }
    case DEVT_ANNOTATION: {
      const auto* a = dynamic_cast<const DexEncodedValueAnnotation*>(v);
      return "@" + type(a->type()) + elements(a->annotations());
    }
    case DEVT_BYTE:
    case DEVT_SHORT:
    case DEVT_CHAR:
    case DEVT_INT:
    case DEVT_LONG:
    case DEVT_FLOAT:
    case DEVT_DOUBLE:
    case DEVT_BOOLEAN:
      return std::to_string(static_cast<int>(v->evtype())) + ":" +
             std::to_string(v->value());
    }
    not_reached();
  }

  std::string elements(const EncodedAnnotations& elems) const {
    std::vector<std::string> parts;
    parts.reserve(elems.size());
    for (const auto& e : elems) {
      parts.push_back(e.string->str_copy() + "=" +
                      value(e.encoded_value.get()));
    }
    std::sort(parts.begin(), parts.end());
    std::string out = "{";
    for (const auto& p : parts) {
      out += p;
      out += ";";
    }
    return out + "}";
  }

  void token(std::string t) const {
    if (m_tokens != nullptr) {
      m_tokens->push_back(std::move(t));
    }
  }

  std::string code(const IRCode* code) const {
    assert_linear(code, m_cls);
    // Every instruction except parameter loads, in order. A parameter's
    // register renders as `p<i>` for the method's i-th parameter (the
    // receiver first), so that which parameter an instruction reads does not
    // depend on the frame size; other registers render as `v<n>`.
    std::vector<const MethodItemEntry*> entries;
    UnorderedMap<reg_t, size_t> parameters;
    for (const auto& mie : InstructionIterable(*code)) {
      if (opcode::is_a_load_param(mie.insn->opcode())) {
        parameters.emplace(mie.insn->dest(), parameters.size());
      } else {
        entries.push_back(&mie);
      }
    }
    auto reg = [&](reg_t r) {
      auto it = parameters.find(r);
      return it == parameters.end() ? "v" + std::to_string(r)
                                    : "p" + std::to_string(it->second);
    };
    // Number branch targets by rendered instruction, not byte offset. A
    // move-result-pseudo belongs to the preceding instruction and gets no
    // number. `at` later adjusts the numbers for omitted `goto`s.
    UnorderedMap<const MethodItemEntry*, size_t> branch_targets_single;
    // Per switch: its case keys and their targets' ordinals.
    UnorderedMap<const MethodItemEntry*,
                 std::vector<std::pair<int32_t, size_t>>>
        switch_cases;
    UnorderedMap<const MethodItemEntry*, size_t> catch_ordinals;
    struct TryRegion {
      size_t start;
      size_t end;
      const MethodItemEntry* catches;
    };
    std::vector<TryRegion> tries;
    std::vector<std::pair<size_t, const MethodItemEntry*>> open_tries;
    size_t ordinal = 0;
    auto counts = [&](const IRInstruction* insn) {
      return !opcode::is_a_move_result_pseudo(insn->opcode());
    };
    for (const auto& mie : *code) {
      switch (mie.type) {
      case MFLOW_OPCODE:
        if (!opcode::is_a_load_param(mie.insn->opcode()) && counts(mie.insn)) {
          ++ordinal;
        }
        break;
      case MFLOW_TARGET:
        if (mie.target->type == BRANCH_MULTI) {
          switch_cases[mie.target->src].emplace_back(mie.target->case_key,
                                                     ordinal);
        } else {
          branch_targets_single[mie.target->src] = ordinal;
        }
        break;
      case MFLOW_TRY:
        if (mie.tentry->type == TRY_START) {
          open_tries.emplace_back(ordinal, mie.tentry->catch_start);
        } else if (!open_tries.empty()) {
          tries.push_back(
              {open_tries.back().first, ordinal, open_tries.back().second});
          open_tries.pop_back();
        }
        break;
      case MFLOW_CATCH:
        catch_ordinals[&mie] = ordinal;
        break;
      case MFLOW_DEX_OPCODE:
      case MFLOW_DEBUG:
      case MFLOW_POSITION:
      case MFLOW_SOURCE_BLOCK:
      case MFLOW_REMARK:
      case MFLOW_FALLTHROUGH:
        break;
      }
    }

    // When a wider instruction such as `const-string/jumbo` puts a branch
    // target out of 16-bit range, D8 writes `if-eq A @k+2; goto B` at k. If
    // nothing else targets that `goto`, the pair renders as `if-ne A @B`, the
    // form D8 writes when B is in range. Ordinals count rendered instructions
    // after the pairs are joined.
    std::vector<const MethodItemEntry*> rendered;
    for (const auto* entry : entries) {
      if (counts(entry->insn)) {
        rendered.push_back(entry);
      }
    }
    UnorderedSet<size_t> targeted;
    for (const auto& [_, ord] : UnorderedIterable(branch_targets_single)) {
      targeted.insert(ord);
    }
    for (const auto& [_, cases] : UnorderedIterable(switch_cases)) {
      for (const auto& [key, ord] : cases) {
        targeted.insert(ord);
      }
    }
    for (const auto& [_, ord] : UnorderedIterable(catch_ordinals)) {
      targeted.insert(ord);
    }
    UnorderedSet<const MethodItemEntry*> joined_jumps;
    std::vector<size_t> dropped;
    UnorderedMap<const MethodItemEntry*, size_t> joined_target;
    for (size_t k = 0; k + 1 < rendered.size(); ++k) {
      const auto* branch = rendered[k];
      const auto* jump = rendered[k + 1];
      auto target = branch_targets_single.find(branch);
      auto jump_target = branch_targets_single.find(jump);
      if (!opcode::is_a_conditional_branch(branch->insn->opcode()) ||
          jump->insn->opcode() != OPCODE_GOTO ||
          target == branch_targets_single.end() || target->second != k + 2 ||
          jump_target == branch_targets_single.end() ||
          targeted.contains(k + 1) || joined_jumps.contains(branch)) {
        continue;
      }
      joined_jumps.insert(jump);
      joined_target[branch] = jump_target->second;
      dropped.push_back(k + 1);
    }
    // What ordinal `ord` becomes after the jumps at `dropped` (ascending) are
    // removed: each earlier dropped jump moves it down by one.
    auto at = [&](size_t ord) {
      return ord - static_cast<size_t>(
                       std::lower_bound(dropped.begin(), dropped.end(), ord) -
                       dropped.begin());
    };

    std::string out;
    std::string line;
    auto flush = [&]() {
      if (!line.empty()) {
        out += "  ";
        out += line;
        out += "\n";
        line.clear();
      }
    };
    for (const auto* entry : entries) {
      const auto* insn = entry->insn;
      auto op = insn->opcode();
      if (opcode::is_a_move_result_pseudo(op)) {
        line += " >" + reg(insn->dest());
        continue;
      }
      if (joined_jumps.contains(entry)) {
        continue;
      }
      flush();
      auto joined = joined_target.find(entry);
      if (joined != joined_target.end()) {
        op = opcode::invert_conditional_branch(op);
      }
      auto name = show(op);
      line = name;
      if (insn->has_dest()) {
        line += " " + reg(insn->dest());
      }
      for (size_t s = 0; s < insn->srcs_size(); ++s) {
        line += " " + reg(insn->src(s));
      }
      if (insn->has_literal()) {
        line += " #" + std::to_string(insn->get_literal());
      }
      std::string ref;
      switch (opcode::ref(op)) {
      case opcode::Ref::None:
      case opcode::Ref::Literal:
      case opcode::Ref::Data:
        break;
      case opcode::Ref::String:
        ref = "s:" + quoted(insn->get_string());
        token("str:" + insn->get_string()->str_copy());
        break;
      case opcode::Ref::Type:
        ref = "t:" + type(insn->get_type());
        break;
      case opcode::Ref::Field: {
        auto search = opcode::is_an_sfield_op(op)   ? FieldSearch::Static
                      : opcode::is_an_ifield_op(op) ? FieldSearch::Instance
                                                    : FieldSearch::Any;
        ref =
            field(insn->get_field(), resolve_field(insn->get_field(), search));
        break;
      }
      case opcode::Ref::Method:
        ref = method(insn->get_method(),
                     resolve_invoke_method(insn, m_caller),
                     kind_of_invoke(op));
        break;
      case opcode::Ref::Proto:
        ref = "p:" + proto(insn->get_proto());
        break;
      case opcode::Ref::MethodHandle:
        ref = method_handle(insn->get_methodhandle());
        break;
      case opcode::Ref::CallSite: {
        const auto* cs = insn->get_callsite();
        ref = "c:" + method_handle(cs->method_handle()) + ";" +
              cs->method_name()->str_copy() + ";" + proto(cs->method_type()) +
              ";";
        for (const auto& arg : cs->args()) {
          ref += value(arg.get());
          ref += ",";
        }
        break;
      }
      case opcode::Ref::SignaturePolymorphic: {
        const auto* sp = insn->get_signature_polymorphic();
        ref = method(sp->method(),
                     resolve_method(sp->method(), MethodSearch::Virtual)) +
              ";p:" + proto(sp->callsite_proto());
        break;
      }
      }
      if (!ref.empty()) {
        line += " ";
        line += ref;
        if (!insn->has_string()) {
          token("ref:" + name + ":" + ref);
        }
      } else if (op == OPCODE_GOTO) {
        token("goto");
      } else {
        token("op:" + name);
      }
      if (insn->has_data()) {
        const auto* data = insn->get_data();
        line += " d:";
        for (size_t u = 0; u < data->data_size(); ++u) {
          line += std::to_string(data->data()[u]);
          line += ",";
        }
      }
      if (op == OPCODE_SWITCH) {
        std::vector<std::pair<int32_t, size_t>> cases;
        auto it = switch_cases.find(entry);
        if (it != switch_cases.end()) {
          cases = it->second;
        }
        std::sort(cases.begin(), cases.end());
        line += " [";
        for (const auto& [key, ord] : cases) {
          line += std::to_string(key) + ":" + std::to_string(at(ord)) + ",";
        }
        line += "]";
      } else if (joined != joined_target.end()) {
        line += " @" + std::to_string(at(joined->second));
      } else if (opcode::is_branch(op)) {
        auto it = branch_targets_single.find(entry);
        line += " @" + (it == branch_targets_single.end()
                            ? std::string("-")
                            : std::to_string(at(it->second)));
      }
    }
    flush();
    for (const auto& region : tries) {
      out += "  try " + std::to_string(at(region.start)) + " " +
             std::to_string(at(region.end)) + " [";
      for (const auto* c = region.catches; c != nullptr; c = c->centry->next) {
        const auto* catch_type = c->centry->catch_type;
        out +=
            (catch_type == nullptr ? std::string("*") : type(catch_type)) + ":";
        auto it = catch_ordinals.find(c);
        out += it == catch_ordinals.end() ? std::string("-")
                                          : std::to_string(at(it->second));
        out += ",";
      }
      out += "]\n";
    }
    return out;
  }

  std::string member_name(const DexMethod* m) const {
    return normalized_method_name(m, m);
  }

  std::string signature(const DexMethod* m) const {
    return std::to_string(m->get_access()) + " " + member_name(m) + " " +
           proto(m->get_proto());
  }

  std::string member(const DexMethod* m) const {
    token("sig:" + member_name(m) + " " + proto(m->get_proto()));
    std::string out = "method " + signature(m) + "\n";
    if (const auto* c = m->get_code()) {
      // Resolving `invoke-super` and method handles needs the calling method.
      m_caller = m;
      out += code(c);
      m_caller = nullptr;
    }
    return out;
  }

 private:
  const DexClass* m_cls;
  const SwitchMappings* m_switch_mappings;
  const MemberDigests* m_member_digests;
  std::vector<std::string>* m_tokens;
  // The method whose code `member` renders.
  mutable const DexMethod* m_caller{nullptr};
};

} // namespace

Renderer::Renderer(const Scope& scope) : m_impl(std::make_unique<Impl>()) {
  walk::parallel::classes(scope, [&](DexClass* cls) {
    m_impl->facts.emplace(cls, compute_facts(cls));
    collect_switch_mappings(cls, &m_impl->switch_mappings);
  });
  // Two rounds: the first writes numbered callees by normalized name, the
  // second by their first-round digests. So a member that only calls another
  // numbered member, as a D8 `$r8$lambda$` bridge calls its `lambda$f$N` body,
  // carries that body's digest, and no digest depends on another of its own
  // round.
  auto digest_numbered_members = [&](const MemberDigests* inner,
                                     MemberDigests* out) {
    walk::parallel::classes(scope, [&](DexClass* cls) {
      for (const auto* m : cls->get_all_methods()) {
        if (m->get_code() == nullptr || !is_numbered_method(m, m)) {
          continue;
        }
        ClassRenderer r(cls, m_impl->switch_mappings, inner,
                        /* tokens */ nullptr);
        out->emplace(
            m, stable_hash::to_base32<64>(stable_hash::fnv1a64(r.member(m))));
      }
    });
  };
  MemberDigests inner_digests;
  digest_numbered_members(/* inner */ nullptr, &inner_digests);
  digest_numbered_members(&inner_digests, &m_impl->member_digests);
}

Renderer::~Renderer() = default;

Rendering Renderer::render(const DexClass* cls) const {
  Rendering rendering;
  const auto& facts = m_impl->facts_of(cls);
  ClassRenderer r(cls, m_impl->switch_mappings, &m_impl->member_digests,
                  &rendering.sketch_tokens);
  rendering.access = cls->get_access();
  const auto* super = cls->get_super_class();
  rendering.super_name = super == nullptr ? std::string() : r.type(super);
  r.token("sup:" + rendering.super_name);
  std::string& text = rendering.text;
  text = "class " + std::to_string(cls->get_access()) + " " +
         rendering.super_name + "\n";
  for (const auto* intf : *cls->get_interfaces()) {
    auto name = r.type(intf);
    r.token("if:" + name);
    text += "if " + name + "\n";
    rendering.interface_names.push_back(std::move(name));
  }
  std::vector<std::string> fields;
  if (!facts.behavioral) {
    for (const auto* f : cls->get_all_fields()) {
      auto line = std::to_string(f->get_access()) + " " + r.field_name(f, f) +
                  " " + r.type(f->get_type());
      r.token("fld:" + line);
      fields.push_back("field " + line + "\n");
    }
  }
  std::sort(fields.begin(), fields.end());
  std::vector<std::string> methods;
  for (const auto* m : cls->get_all_methods()) {
    if (facts.behavioral && method::is_any_init(m)) {
      continue;
    }
    methods.push_back(r.member(m));
  }
  std::sort(methods.begin(), methods.end());
  for (const auto& f : fields) {
    text += f;
  }
  for (const auto& m : methods) {
    text += m;
  }
  bool static_values = std::any_of(cls->get_sfields().begin(),
                                   cls->get_sfields().end(), [](auto* f) {
                                     const auto* v = f->get_static_value();
                                     return v != nullptr && !v->is_zero();
                                   });
  text += static_values ? "static-values 1\n" : "static-values 0\n";
  rendering.origin_offset = text.size();

  std::vector<std::string> origin;
  if (const auto* annos = cls->get_anno_set()) {
    for (const auto& anno : annos->get_annotations()) {
      const auto* t = anno->type();
      if (t == type::dalvik_annotation_EnclosingMethod()) {
        for (const auto& e : anno->anno_elems()) {
          if (e.encoded_value->evtype() != DEVT_METHOD) {
            continue;
          }
          auto* m =
              dynamic_cast<const DexEncodedValueMethod*>(e.encoded_value.get())
                  ->method();
          // A declaration, not a call: inherited methods do not count.
          rendering.enclosing_name = normalized_method_name(m, m->as_def());
          origin.push_back(
              "origin EnclosingMethod EM:" + r.type(m->get_class()) + "." +
              rendering.enclosing_name + "\n");
        }
      } else if (t == type::dalvik_annotation_EnclosingClass() ||
                 t == type::dalvik_annotation_InnerClass()) {
        bool inner = t == type::dalvik_annotation_InnerClass();
        if (inner) {
          rendering.has_inner_class = true;
          for (const auto& e : anno->anno_elems()) {
            if (e.string->str() == "name" &&
                e.encoded_value->evtype() == DEVT_NULL) {
              rendering.inner_class_is_anonymous = true;
            }
          }
        }
        origin.push_back(std::string("origin ") +
                         (inner ? "InnerClass " : "EnclosingClass ") +
                         r.elements(anno->anno_elems()) + "\n");
      }
    }
  }
  std::sort(origin.begin(), origin.end());
  for (const auto& o : origin) {
    text += o;
  }
  return rendering;
}

StableName derive(std::string_view prefix, const Rendering& rendering) {
  StableName name;
  name.prefix = std::string(prefix);
  name.body = stable_hash::fnv1a64(rendering.text);
  name.host = stable_hash::fnv1a64(
      std::string_view(rendering.text).substr(0, rendering.origin_offset));
  name.site = stable_hash::fnv1a32(rendering.enclosing_name);

  const auto& sup = rendering.super_name;
  if (prefix.ends_with('$') ||
      ((rendering.access & ACC_SYNTHETIC) != 0 && !rendering.has_inner_class)) {
    name.kind = Kind::D8_LAMBDA;
  } else if (sup == "Lambda" || sup.ends_with("SuspendLambda") ||
             sup.find("Continuation") != std::string::npos ||
             std::any_of(rendering.interface_names.begin(),
                         rendering.interface_names.end(),
                         [](const std::string& i) {
                           return is_kotlin_function_interface(i);
                         })) {
    name.kind = Kind::KOTLIN;
  } else if (rendering.inner_class_is_anonymous) {
    name.kind = Kind::ANONYMOUS;
  } else {
    name.kind = Kind::OTHER;
  }

  // MinHash: each token's hash includes its occurrence number, so repeats count
  // as a multiset. Slot j keeps the low 8 bits of the smallest salted mix over
  // all token hashes. With no tokens, every slot is 0.
  std::vector<uint64_t> hashes;
  hashes.reserve(rendering.sketch_tokens.size());
  UnorderedMap<std::string_view, uint32_t> occurrences;
  for (const auto& t : rendering.sketch_tokens) {
    uint32_t occurrence = occurrences[t]++;
    hashes.push_back(stable_hash::Fnv1a64()
                         .add(t)
                         .add_byte(0)
                         .add_le32(occurrence)
                         .digest());
  }
  if (!hashes.empty()) {
    for (size_t j = 0; j < SKETCH_SLOTS; ++j) {
      uint64_t salt = static_cast<uint64_t>(j + 1) * 0x9E3779B97F4A7C15ULL;
      uint64_t min = std::numeric_limits<uint64_t>::max();
      for (auto h : hashes) {
        min = std::min(min, stable_hash::splitmix64_mix(h ^ salt));
      }
      name.sketch[j] = static_cast<uint8_t>(min & 0xFF);
    }
  }
  return name;
}

std::optional<std::string_view> class_prefix(const DexClass* cls) {
  return ordinal_prefix(deobfuscated_name(cls));
}

std::optional<StableName> compute(const Renderer& renderer,
                                  const DexClass* cls,
                                  uint32_t* sketch_items) {
  auto prefix = class_prefix(cls);
  if (!prefix) {
    return std::nullopt;
  }
  auto rendering = renderer.render(cls);
  if (sketch_items != nullptr) {
    *sketch_items = static_cast<uint32_t>(rendering.sketch_tokens.size());
  }
  return derive(*prefix, rendering);
}

UnorderedMap<const DexClass*, StableName> compute_all(
    const Scope& scope, UnorderedMap<const DexClass*, uint32_t>* sketch_items) {
  if (sketch_items != nullptr) {
    sketch_items->clear();
  }
  Renderer renderer(scope);
  InsertOnlyConcurrentMap<const DexClass*, std::pair<StableName, uint32_t>>
      names;
  walk::parallel::classes(scope, [&](DexClass* cls) {
    uint32_t items = 0;
    if (auto name = compute(renderer, cls, &items)) {
      names.emplace(cls, std::make_pair(std::move(*name), items));
    }
  });
  UnorderedMap<const DexClass*, StableName> result;
  result.reserve(names.size());
  for (auto& [cls, name_and_items] : UnorderedIterable(names)) {
    result.emplace(cls, name_and_items.first);
    if (sketch_items != nullptr) {
      sketch_items->emplace(cls, name_and_items.second);
    }
  }
  return result;
}

Index::Index(const UnorderedMap<const DexClass*, StableName>& names,
             const UnorderedMap<const DexClass*, uint32_t>& sketch_items) {
  m_entries.reserve(names.size());
  for (const auto& [cls, name] : UnorderedIterable(names)) {
    auto items = sketch_items.find(cls);
    always_assert_log(items != sketch_items.end(),
                      "No sketch item count for %s", SHOW(cls));
    m_entries.push_back({cls, &name, items->second});
  }
  // Sort by deobfuscated name. When a ProGuard map gives two classes one name,
  // order them by their dex names (`compare_dexclasses`); those are the input's
  // names only if the index is built before any pass renames a class.
  std::sort(m_entries.begin(), m_entries.end(),
            [](const Entry& a, const Entry& b) {
              auto na = deobfuscated_name(a.cls);
              auto nb = deobfuscated_name(b.cls);
              return na != nb ? na < nb : compare_dexclasses(a.cls, b.cls);
            });
  for (const auto& e : m_entries) {
    const auto& n = *e.stable_name;
    m_by_body[{n.prefix, n.body}].push_back(&e);
    m_by_site[{n.prefix, n.kind, n.site}].push_back(&e);
    m_by_host[{std::string(outer_class(n.prefix)), n.host}].push_back(&e);
  }
}

bool text_contains_stable_name(std::string_view text) {
  auto is_base32 = [](char c) {
    return (c >= 'a' && c <= 'z') || (c >= '2' && c <= '7');
  };
  for (auto pos = text.find(SEPARATOR); pos != std::string_view::npos;
       pos = text.find(SEPARATOR, pos + 1)) {
    auto end = pos + 1 + SUFFIX_WIDTH;
    if (end > text.size() ||
        !std::all_of(text.begin() + pos + 1, text.begin() + end, is_base32) ||
        (end < text.size() && is_base32(text[end]))) {
      continue;
    }
    return true;
  }
  return false;
}

std::string_view outer_class(std::string_view prefix) {
  auto slash = prefix.rfind('/');
  size_t simple = slash == std::string_view::npos ? 0 : slash + 1;
  // A package may contain `$`; the simple name's first segment ends at the
  // first `$` after its first character (as for `ordinal_prefix`).
  return prefix.substr(0, prefix.find('$', simple + 1));
}

namespace {

constexpr double FLOOR = 0.5;
constexpr double MARGIN = 0.1;
// A lone class at a site needs 2 of its 32 slots to equal the row's: when the
// class a row names is gone, the one class left at its site can be unrelated
// code. Independent uniform 8-bit slots would agree in at least one of 32
// about 1 time in 8, and in two or more under 1 time in 100; unrelated classes
// that share parts, such as a superclass, agree more often.
constexpr double LONE_CLASS_FLOOR = 2.0 / SKETCH_SLOTS;

template <typename Map, typename Key>
const typename Map::mapped_type* find_entries(const Map& map, const Key& key) {
  auto it = map.find(key);
  return it == map.end() ? nullptr : &it->second;
}

template <typename Entries>
std::vector<const DexClass*> classes_of(const Entries& entries) {
  std::vector<const DexClass*> out;
  out.reserve(entries.size());
  for (const auto* e : entries) {
    out.push_back(e->cls);
  }
  return out;
}

} // namespace

std::map<std::string, Resolution> resolve(const std::vector<std::string>& rows,
                                          const Index& index,
                                          ResolveMode mode) {
  std::map<std::string, Resolution> out;
  std::map<std::string, StableName> parsed;
  for (const auto& row : rows) {
    if (out.count(row) != 0) {
      continue;
    }
    out[row];
    if (auto name = StableName::parse_descriptor(row)) {
      parsed.emplace(row, std::move(*name));
    }
  }

  UnorderedSet<const DexClass*> claimed;
  std::vector<const std::string*> unresolved;
  for (const auto& [row, name] : parsed) {
    const auto* found =
        find_entries(index.m_by_body, std::make_pair(name.prefix, name.body));
    if (found != nullptr) {
      auto& res = out[row];
      res.classes = classes_of(*found);
      res.match = Match::EXACT;
      for (const auto* c : res.classes) {
        claimed.insert(c);
      }
    } else {
      unresolved.push_back(&row);
    }
  }
  if (mode == ResolveMode::EXACT_ONLY) {
    return out;
  }

  // Site and sketch, against the exact step's claims only.
  using SiteKey = std::tuple<std::string, Kind, uint32_t>;
  auto site_key = [](const StableName& n) {
    return SiteKey{n.prefix, n.kind, n.site};
  };
  std::map<SiteKey, std::vector<const std::string*>> rows_at_site;
  for (const auto* row : unresolved) {
    rows_at_site[site_key(parsed.at(*row))].push_back(row);
  }
  std::vector<std::pair<const std::string*, Resolution>> picks;
  std::vector<const std::string*> no_site;
  for (const auto* row : unresolved) {
    const auto& name = parsed.at(*row);
    const auto* site = find_entries(index.m_by_site, site_key(name));
    if (site == nullptr) {
      no_site.push_back(row);
      continue;
    }
    const auto& at_site = rows_at_site.at(site_key(name));
    bool rivals = at_site.size() > 1;
    if (site->size() == 1 && !rivals && !claimed.contains((*site)[0]->cls)) {
      const auto* lone = (*site)[0];
      if (name.similarity(*lone->stable_name) >= LONE_CLASS_FLOOR) {
        picks.emplace_back(row, Resolution{{lone->cls}, Match::SITE});
      } else {
        // Not claimed: another row's outer step may still take the class.
        out[*row].match = Match::AMBIGUOUS;
      }
      continue;
    }
    const Index::Entry* best = nullptr;
    double s1 = -1;
    double s2 = 0;
    for (const auto* e : *site) {
      double s = name.similarity(*e->stable_name);
      if (s > s1) {
        s2 = std::max(s2, s1);
        s1 = s;
        best = e;
      } else {
        s2 = std::max(s2, s);
      }
    }
    double rival = 0;
    for (const auto* other : at_site) {
      if (other != row) {
        rival =
            std::max(rival, parsed.at(*other).similarity(*best->stable_name));
      }
    }
    // One changed item can affect a larger share of a small class's sketch.
    // Require a larger lead for small candidates. The row has no item count, so
    // use the best candidate's count.
    double margin = std::max(MARGIN, 2.0 / (best->sketch_items + 2.0));
    bool clear = s1 >= FLOOR && s1 - s2 >= margin && s1 - rival >= margin;
    if (claimed.contains(best->cls)) {
      out[*row].match = clear ? Match::DUPLICATE : Match::AMBIGUOUS;
    } else if (clear) {
      picks.emplace_back(row, Resolution{{best->cls}, Match::SKETCH});
    } else {
      out[*row].match = Match::AMBIGUOUS;
    }
  }
  for (auto& [row, res] : picks) {
    claimed.insert(res.classes[0]);
    out[*row] = std::move(res);
  }

  // Outer, only for rows whose site has no class.
  std::map<std::pair<std::string, uint64_t>, size_t> rows_with_host;
  for (const auto& [row, name] : parsed) {
    ++rows_with_host[{std::string(outer_class(name.prefix)), name.host}];
  }
  for (const auto* row : no_site) {
    const auto& name = parsed.at(*row);
    std::pair<std::string, uint64_t> key{std::string(outer_class(name.prefix)),
                                         name.host};
    const auto* host = find_entries(index.m_by_host, key);
    if (host != nullptr && host->size() == 1 &&
        !claimed.contains((*host)[0]->cls) && rows_with_host.at(key) == 1) {
      out[*row] = Resolution{{(*host)[0]->cls}, Match::OUTER};
    }
  }
  return out;
}

void ResolutionCounts::count(
    const std::map<std::string, Resolution>& resolutions) {
  distinct += resolutions.size();
  for (const auto& [_, res] : resolutions) {
    switch (res.match) {
    case Match::EXACT:
      ++exact;
      break;
    case Match::SITE:
      ++site;
      break;
    case Match::SKETCH:
      ++sketch;
      break;
    case Match::OUTER:
      ++outer;
      break;
    case Match::DUPLICATE:
      ++duplicate;
      break;
    case Match::AMBIGUOUS:
      ++ambiguous;
      break;
    case Match::UNMATCHED:
      ++unmatched;
      break;
    }
    if (res.classes.size() > 1) {
      ++shared;
    }
  }
}

std::vector<std::pair<std::string, size_t>> ResolutionCounts::items() const {
  return {{"rows", rows},           {"distinct", distinct},
          {"exact", exact},         {"site", site},
          {"sketch", sketch},       {"outer", outer},
          {"duplicate", duplicate}, {"ambiguous", ambiguous},
          {"unmatched", unmatched}, {"shared", shared},
          {"merged", merged}};
}

namespace {

// The merges recorded in one RedexContext.
struct MergeRecord {
  UnorderedMap<const DexType*, std::vector<const DexClass*>> members;
  UnorderedMap<const DexClass*, const DexType*> merger;
};

// One record per live context, so that switching `g_redex` keeps each
// context's merges. A record is erased when its context is destroyed, so a
// new context at the same address starts empty.
struct MergeRecords {
  std::mutex mutex;
  // Counts every recorded merge, in any context; never decreases.
  uint64_t epoch{0};
  UnorderedMap<const RedexContext*, MergeRecord> by_context;

  // The record of `g_redex`. Requires `mutex`.
  MergeRecord& current();
};

MergeRecords& merge_records() {
  static MergeRecords records;
  return records;
}

MergeRecord& MergeRecords::current() {
  const RedexContext* context = g_redex;
  auto [it, inserted] = by_context.try_emplace(context);
  if (inserted && g_redex != nullptr) {
    g_redex->add_destruction_task([context] {
      auto& records = merge_records();
      std::lock_guard<std::mutex> lock(records.mutex);
      records.by_context.erase(context);
    });
  }
  return it->second;
}

} // namespace

void record_merge(const DexType* survivor, const DexClass* member) {
  assert_log(survivor != member->get_type(), "%s absorbs itself", SHOW(member));
  auto& records = merge_records();
  std::lock_guard<std::mutex> lock(records.mutex);
  auto& record = records.current();
  assert_log(record.merger.count(member) == 0, "%s is merged twice",
             SHOW(member));
  const auto* survivor_cls = type_class(survivor);
  assert_log(survivor_cls != nullptr && record.merger.count(survivor_cls) == 0,
             "%s absorbs %s after being merged itself", SHOW(survivor),
             SHOW(member));
  std::vector<const DexClass*> inherited;
  auto it = record.members.find(member->get_type());
  if (it != record.members.end()) {
    inherited = std::move(it->second);
    record.members.erase(member->get_type());
  }
  auto& absorbed = record.members[survivor];
  for (const auto* cls : inherited) {
    absorbed.push_back(cls);
    record.merger[cls] = survivor;
  }
  absorbed.push_back(member);
  record.merger[member] = survivor;
  ++records.epoch;
}

uint64_t naming_epoch() {
  uint64_t merges = 0;
  {
    auto& records = merge_records();
    std::lock_guard<std::mutex> lock(records.mutex);
    merges = records.epoch;
  }
  return merges + (g_redex != nullptr ? g_redex->type_renames() : 0);
}

std::vector<const DexClass*> merged_members(const DexType* survivor) {
  std::vector<const DexClass*> result;
  {
    auto& records = merge_records();
    std::lock_guard<std::mutex> lock(records.mutex);
    auto& record = records.current();
    auto it = record.members.find(survivor);
    if (it != record.members.end()) {
      result = it->second;
    }
  }
  std::sort(result.begin(), result.end(), compare_dexclasses);
  return result;
}

const DexType* merger_of(const DexClass* member) {
  auto& records = merge_records();
  std::lock_guard<std::mutex> lock(records.mutex);
  auto& record = records.current();
  auto it = record.merger.find(member);
  return it == record.merger.end() ? nullptr : it->second;
}

std::vector<std::pair<std::string, std::string>> key_file_lines(
    const Scope& scope,
    const UnorderedMap<const DexClass*, StableName>& names,
    const UnorderedSet<const DexClass*>& input_classes) {
  // A name without an ordinal can still read as a stable name (a Kotlin
  // class can be named `Feed#` and 86 base32 characters with backticks); as
  // a value, a reader would take it for one.
  auto reads_as_stable_name = [](std::string_view name) {
    return StableName::parse_descriptor(name).has_value();
  };
  // An input class without an ordinal is named by its input name, which
  // identifies it only when no other input class has that name.
  UnorderedMap<std::string_view, size_t> input_names;
  for (const auto* c : UnorderedIterable(input_classes)) {
    ++input_names[deobfuscated_name(c)];
  }
  auto value_of = [&](const DexClass* c) -> std::optional<std::string> {
    auto it = names.find(c);
    if (it != names.end()) {
      return it->second.descriptor();
    }
    auto name = deobfuscated_name(c);
    if (!input_classes.contains(c) || has_compiler_ordinal(name) ||
        reads_as_stable_name(name) || input_names.at(name) != 1) {
      return std::nullopt;
    }
    return std::string(name);
  };
  InsertOnlyConcurrentMap<std::string, std::vector<std::string>> by_class;
  InsertOnlyConcurrentSet<std::string> seen;
  InsertOnlyConcurrentSet<std::string> shared;
  walk::parallel::classes(scope, [&](DexClass* cls) {
    auto name = deobfuscated_name(cls);
    // Count every output class's name, even one with no lines; otherwise a
    // class that shares its name would be credited with the other class's
    // values.
    if (!seen.insert(std::string(name)).second) {
      shared.insert(std::string(name));
    }
    std::vector<std::string> member_values;
    for (const auto* member : merged_members(cls->get_type())) {
      if (auto value = value_of(member)) {
        member_values.push_back(std::move(*value));
      }
    }
    if (!has_compiler_ordinal(name) &&
        (member_values.empty() || reads_as_stable_name(name))) {
      return;
    }
    // `-`: no identifiable input value, as for a class Redex created.
    auto own = value_of(cls).value_or("-");
    // In the order of their UTF-8 text, as the key file is.
    std::sort(member_values.begin(), member_values.end(),
              [](const std::string& a, const std::string& b) {
                return mutf8_to_utf8(a) < mutf8_to_utf8(b);
              });
    member_values.erase(std::unique(member_values.begin(), member_values.end()),
                        member_values.end());
    std::erase(member_values, own);
    std::vector<std::string> values{std::move(own)};
    values.insert(values.end(), std::make_move_iterator(member_values.begin()),
                  std::make_move_iterator(member_values.end()));
    by_class.emplace(std::string(name), std::move(values));
  });
  std::vector<std::pair<std::string, std::string>> lines;
  for (auto& [cls, values] :
       unordered_to_ordered(by_class, [](const auto& a, const auto& b) {
         return a.first < b.first;
       })) {
    if (shared.count(cls) != 0) {
      continue;
    }
    for (auto& value : values) {
      lines.emplace_back(cls, std::move(value));
    }
  }
  return lines;
}

void write_key_file(
    std::ostream& out,
    const std::vector<std::pair<std::string, std::string>>& lines) {
  std::vector<std::pair<std::string, std::string>> utf8;
  utf8.reserve(lines.size());
  for (const auto& [cls, value] : lines) {
    utf8.emplace_back(mutf8_to_utf8(cls), mutf8_to_utf8(value));
  }
  // Sort after transcoding: modified UTF-8 puts a character outside the Basic
  // Multilingual Plane (a surrogate pair, `ED ...`) before U+E000..U+FFFF, and
  // UTF-8 puts it after. Lines of one class keep their input order.
  std::stable_sort(utf8.begin(), utf8.end(), [](const auto& a, const auto& b) {
    return a.first < b.first;
  });
  for (const auto& [cls, value] : utf8) {
    out << cls << '\t' << value << '\n';
  }
}

} // namespace stable_class_key
