/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "DexVt.h"

#include <algorithm>
#include <fstream>
#include <functional>
#include <iterator>
#include <map>
#include <optional>
#include <set>
#include <tuple>
#include <unordered_map>
#include <variant>

#include <boost/io/quoted.hpp>
#include <json/value.h>
#include <json/writer.h>
#include <memory>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "BaselineProfile.h"
#include "BlockOffsetSink.h"
#include "CallGraph.h"
#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Debug.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexEncoding.h"
#include "DexOutput.h"
#include "DexPosition.h"
#include "DexUtil.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IRList.h"
#include "IROpcode.h"
#include "Liveness.h"
#include "LoopInfo.h"
#include "MethodOverrideGraph.h"
#include "MethodProfiles.h"
#include "RedexContext.h"
#include "Resolver.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "Trace.h"
#include "TypeUtil.h"
#include "Walkers.h"
#include "WorkQueue.h"

namespace dexvt {

namespace {
// Descriptors are interned MUTF-8, while JsonCpp accepts UTF-8. Decode before
// serialization so supplementary identifiers retain their catalog join key.
std::string json_descriptor(const std::string& value) {
  return mutf8_to_utf8(value);
}

// The deobfuscated method name is fully-qualified ("Lclass;.name:proto"); strip
// the class prefix so the record's `method` field holds just "name:proto"
// (class is a separate field; the full canonical id is `obfuscated_name`).
std::string bare_method(const std::string& full_deobf) {
  auto pos = full_deobf.find(";.");
  return pos == std::string::npos ? full_deobf : full_deobf.substr(pos + 2);
}

// Replace TAB/newline so a value is safe to embed in a TSV/ctags field.
std::string tsv_safe(std::string s) {
  for (char& c : s) {
    if (c == '\t' || c == '\n' || c == '\r') {
      c = ' ';
    }
  }
  return s;
}

void append_json_string(std::string& out, auto value) {
  // Jsoncpp's unescaped fast path expects a NUL terminator even when given
  // a length. Append unescaped views directly so that their bounds are kept.
  if (std::none_of(value.begin(), value.end(), [](unsigned char c) {
        return c < 0x20 || c > 0x7f || c == '"' || c == '\\';
      })) {
    out += '"';
    out += value;
    out += '"';
    return;
  }

  // Older system jsoncpp versions have only the NUL-terminated overload.
  if constexpr (requires {
                  Json::valueToQuotedString(value.data(), value.size());
                }) {
    out += Json::valueToQuotedString(value.data(), value.size());
  } else {
    static const auto compact_writer = [] {
      Json::StreamWriterBuilder builder;
      builder["indentation"] = "";
      return builder;
    }();
    out += Json::writeString(
        compact_writer, Json::Value(value.data(), value.data() + value.size()));
  }
}

/*
 * Appends JSON text to `out` exactly as the export's Json::StreamWriter (no
 * indentation, reals to 7 significant digits) writes the same values, without
 * building a Json::Value tree. Jsoncpp formats the numbers and strings.
 * Json::Value writes an object's members sorted by key, so callers
 * must add each object's keys in strictly increasing order, which `key`
 * asserts. `key` keeps a `std::string_view` of the object's last key to check
 * the next one against, so a key's text must stay valid until the next key of
 * its object, or the object's end. Calls nest as the JSON does: each end_*
 * must match the innermost open container, and key is called only when that
 * container is an object, followed by exactly one value or begin_*.
 */
class JsonWriter {
 public:
  explicit JsonWriter(std::string& out) : m_out(out) {}

  void begin_object() {
    before_value();
    m_out += '{';
    m_frames.emplace_back(/* is_array */ false);
  }
  void end_object() {
    m_frames.pop_back();
    m_out += '}';
  }
  void begin_array() {
    before_value();
    m_out += '[';
    m_frames.emplace_back(/* is_array */ true);
  }
  void end_array() {
    m_frames.pop_back();
    m_out += ']';
  }
  void key(std::string_view key) {
    Frame& frame = m_frames.back();
    redex_assert(!frame.is_array);
    redex_assert(frame.first || frame.last_key < key);
    if (!frame.first) {
      m_out += ',';
    }
    frame.first = false;
    frame.last_key = key;
    append_json_string(m_out, key);
    m_out += ':';
  }
  void uint(uint64_t value) {
    before_value();
    m_out += Json::valueToString(static_cast<Json::LargestUInt>(value));
  }
  void int64(int64_t value) {
    before_value();
    m_out += Json::valueToString(static_cast<Json::LargestInt>(value));
  }
  void real(double value) {
    before_value();
    m_out += Json::valueToString(value, kRealPrecision,
                                 Json::PrecisionType::significantDigits);
  }
  void boolean(bool value) {
    before_value();
    m_out += Json::valueToString(value);
  }
  void null() {
    before_value();
    m_out += "null";
  }
  void string(std::string_view value) {
    before_value();
    append_json_string(m_out, value);
  }

  // The export writer's `precision` (significant digits for reals).
  static constexpr unsigned kRealPrecision = 7;

 private:
  struct Frame {
    explicit Frame(bool is_array) : is_array(is_array) {}
    bool is_array;
    bool first{true};
    std::string_view last_key;
  };
  // An array element after the first follows a comma; an object member's
  // value follows its key.
  void before_value() {
    if (m_frames.empty() || !m_frames.back().is_array) {
      return;
    }
    if (!m_frames.back().first) {
      m_out += ',';
    }
    m_frames.back().first = false;
  }

  std::string& m_out;
  std::vector<Frame> m_frames;
};

// Short lowercase word for a CFG edge type (the vocabulary of ControlFlow's
// Edge printer, minus its pointer-bearing verbosity).
std::string_view edge_word(cfg::EdgeType t) {
  switch (t) {
  case cfg::EDGE_GOTO:
    return "goto";
  case cfg::EDGE_BRANCH:
    return "branch";
  case cfg::EDGE_THROW:
    return "throw";
  case cfg::EDGE_GHOST:
    return "ghost";
  case cfg::EDGE_TYPE_SIZE:
    break; // sentinel, not a real edge
  }
  return "edge";
}

// Deterministic, diffable CFG text. redex's show(cfg, code_only) prefixes every
// line with a live MethodItemEntry heap address (Show.cpp: `o << "[" << &mie`),
// which is non-reproducible across runs and breaks byte-stable/diffable output.
// Render our own from the same CFG: blocks in ascending id order, opcode lines
// only (via the pointer-free show(insn)), and branch structure as a sorted
// successor list -- targets are CFG edges, never inline in the instruction
// text.
std::string render_disasm(const cfg::ControlFlowGraph& cfg) {
  std::vector<cfg::Block*> blocks = cfg.blocks();
  std::sort(blocks.begin(), blocks.end(),
            [](const cfg::Block* a, const cfg::Block* b) {
              return a->id() < b->id();
            });
  const cfg::Block* entry = cfg.entry_block();
  std::ostringstream ss;
  for (cfg::Block* b : blocks) {
    ss << 'B' << b->id() << (b == entry ? ": entry\n" : ":\n");
    for (const auto& mie : *b) {
      if (mie.type == MFLOW_OPCODE) {
        const IRInstruction* insn = mie.insn;
        if (insn->has_string()) {
          // Dex strings are MUTF-8: a supplementary char (e.g. an emoji) is a
          // surrogate pair, invalid as UTF-8, so the default show() emits bytes
          // the NDJSON writer then mangles to U+FFFD. Re-render the trailing
          // string operand via show_escaped, which decodes MUTF-8 -> proper
          // UTF-8.
          const std::string line = show(insn);
          const auto q = line.find('"');
          ss << "  " << (q == std::string::npos ? line : line.substr(0, q));
          if (q != std::string::npos) {
            ss << boost::io::quoted(show_escaped(insn->get_string()));
          }
          ss << '\n';
        } else {
          ss << "  " << json_descriptor(show(insn)) << '\n';
        }
      }
    }
    std::vector<std::pair<size_t, std::string_view>> succs;
    for (const cfg::Edge* e : b->succs()) {
      if (e->target() != nullptr) {
        succs.emplace_back(e->target()->id(), edge_word(e->type()));
      }
    }
    std::sort(succs.begin(), succs.end());
    if (!succs.empty()) {
      ss << "  ->";
      for (const auto& [target_id, word] : succs) {
        ss << ' ' << word << " B" << target_id;
      }
      ss << '\n';
    }
  }
  return ss.str();
}

// The method's loops: LoopInfo's loops (its WTO components) on this CFG, with
// LoopInfo's nesting. Every edge counts, throw edges included, so a retry loop
// that only returns to its header through a catch handler is a loop, exactly
// as it is for SyntheticBlockCountsPass.
//
// Output order is (depth, header id): deterministic, and a parent always
// precedes its children.
void capture_loops(const cfg::ControlFlowGraph& cfg, MethodRecord* rec) {
  loop_impl::LoopInfo loop_info(cfg);
  if (loop_info.num_loops() == 0) {
    return;
  }
  struct Found {
    loop_impl::Loop* loop;
    uint32_t header;
    int depth;
  };
  std::vector<Found> order;
  order.reserve(loop_info.num_loops());
  for (auto& loop : loop_info) {
    order.push_back(Found{&loop, static_cast<uint32_t>(loop.get_header()->id()),
                          loop.get_loop_depth()});
  }
  std::sort(order.begin(), order.end(), [](const Found& a, const Found& b) {
    return a.depth != b.depth ? a.depth < b.depth : a.header < b.header;
  });
  UnorderedMap<const loop_impl::Loop*, int32_t> position;
  for (size_t pos = 0; pos < order.size(); ++pos) {
    position.emplace(order[pos].loop, static_cast<int32_t>(pos));
  }
  rec->loops.reserve(order.size());
  for (const auto& found : order) {
    const auto* parent = found.loop->get_parent_loop();
    rec->loops.push_back(
        LoopRecord{found.header, parent == nullptr ? -1 : position.at(parent)});
  }
  for (auto* block : cfg.blocks()) {
    if (const auto* loop = loop_info.get_loop_for(block)) {
      rec->block_loop.emplace_back(static_cast<uint32_t>(block->id()),
                                   static_cast<uint32_t>(position.at(loop)));
    }
  }
  std::sort(rec->block_loop.begin(), rec->block_loop.end());
}
// redex-debug-line-map-v2 files each method under DexOutput's method_to_id key:
// (index of the method in its dex << 32) | the first four bytes of that dex's
// signature. The export records the index per method and the signature once per
// dex, so the read side can rebuild the key and find a method's line stacks
// without parsing any dex.
struct LineMapKeys {
  std::map<std::string, uint32_t> dex_signatures; // dex tag -> signature
  UnorderedMap<const DexMethod*, uint32_t> dex_method_idx;
};

// Splits each method's key into its two halves. Every method of one dex carries
// the same signature; a dex whose methods disagree gets none, so no key is
// built for it rather than a wrong one.
LineMapKeys split_line_map_keys(
    const std::vector<const DexMethod*>& order,
    const UnorderedMap<DexMethod*, uint64_t>* method_to_id,
    const std::function<const std::string&(const DexMethod*)>& dex_of) {
  LineMapKeys keys;
  if (method_to_id == nullptr) {
    return keys;
  }
  std::set<std::string> conflicting_dexes;
  for (const DexMethod* method : order) {
    auto it = method_to_id->find(const_cast<DexMethod*>(method));
    if (it == method_to_id->end()) {
      continue;
    }
    keys.dex_method_idx.emplace(method,
                                static_cast<uint32_t>(it->second >> 32));
    const std::string& dex = dex_of(method);
    if (dex.empty()) {
      continue;
    }
    const auto signature = static_cast<uint32_t>(it->second & 0xffffffffu);
    auto [sig_it, inserted] = keys.dex_signatures.emplace(dex, signature);
    if (!inserted && sig_it->second != signature) {
      conflicting_dexes.insert(dex);
    }
  }
  for (const auto& dex : conflicting_dexes) {
    TRACE(MAIN, 1,
          "[dexvt] methods of %s carry different dex signatures; no line map "
          "key is recorded for it",
          dex.c_str());
    keys.dex_signatures.erase(dex);
  }
  return keys;
}

// A type's name as the class records spell it: the deobfuscated name of its
// class definition (type_class: a class of the app or an external class) when
// it has one, else the type's own descriptor.
std::string deobfuscated_type_name(const DexType* type) {
  if (const auto* cls = type_class(type); cls != nullptr) {
    auto name = cls->get_deobfuscated_name_or_empty_copy();
    if (!name.empty()) {
      return name;
    }
  }
  return show(type);
}

// A type's name as the catalog keys classes (deobfuscated_type_name), each
// array dimension kept as its `[`.
std::string xref_type_name(const DexType* type) {
  return json_descriptor(
      std::string(type::get_array_level(type), '[') +
      deobfuscated_type_name(type::get_element_type_if_array(type)));
}

// The instructions with a move-result-pseudo whose register is dead right after
// it: their value is never read. Liveness needs the CFG's exit block, so the
// caller passes a CFG it owns.
UnorderedSet<const IRInstruction*> unused_results(cfg::ControlFlowGraph& cfg) {
  cfg.calculate_exit_block();
  LivenessFixpointIterator liveness(cfg);
  liveness.run(LivenessDomain());
  UnorderedSet<const IRInstruction*> dead_results;
  for (auto* block : cfg.blocks()) {
    auto live = liveness.get_live_out_vars_at(block);
    for (auto it = block->rbegin(); it != block->rend(); ++it) {
      if (it->type != MFLOW_OPCODE) {
        continue;
      }
      IRInstruction* insn = it->insn;
      if (opcode::is_a_move_result_pseudo(insn->opcode()) &&
          !live.contains(insn->dest())) {
        dead_results.insert(insn);
      }
      liveness.analyze_instruction(insn, &live);
    }
  }
  // In a try region the CFG ends a block after an instruction that can throw,
  // so its move-result-pseudo starts the next block:
  // primary_instruction_of_move_result follows that edge.
  UnorderedSet<const IRInstruction*> unused;
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (dead_results.count(it->insn) != 0) {
      unused.insert(cfg.primary_instruction_of_move_result(it)->insn);
    }
  }
  return unused;
}

// The kind of reference `insn` makes, if it makes one an xref records.
std::optional<XrefKind> xref_kind(const IRInstruction* insn) {
  const IROpcode op = insn->opcode();
  if (opcode::is_invoke_static(op)) {
    return XrefKind::InvokeStatic;
  }
  if (opcode::is_invoke_direct(op)) {
    return XrefKind::InvokeDirect;
  }
  if (opcode::is_invoke_virtual(op)) {
    return XrefKind::InvokeVirtual;
  }
  if (opcode::is_invoke_super(op)) {
    return XrefKind::InvokeSuper;
  }
  if (opcode::is_invoke_interface(op)) {
    return XrefKind::InvokeInterface;
  }
  if (opcode::is_an_sget(op)) {
    return XrefKind::Sget;
  }
  if (opcode::is_an_sput(op)) {
    return XrefKind::Sput;
  }
  if (opcode::is_an_iget(op)) {
    return XrefKind::Iget;
  }
  if (opcode::is_an_iput(op)) {
    return XrefKind::Iput;
  }
  if (opcode::is_new_instance(op)) {
    return XrefKind::NewInstance;
  }
  if (opcode::is_new_array(op)) {
    return XrefKind::NewArray;
  }
  if (opcode::is_filled_new_array(op)) {
    return XrefKind::FilledNewArray;
  }
  if (opcode::is_check_cast(op)) {
    return XrefKind::CheckCast;
  }
  if (opcode::is_instance_of(op)) {
    return XrefKind::InstanceOf;
  }
  if (opcode::is_const_class(op)) {
    return XrefKind::ConstClass;
  }
  if (opcode::is_const_string(op)) {
    return XrefKind::ConstString;
  }
  return std::nullopt;
}

// A reference's target as capture resolves it (XrefRecord has the contract).
using XrefTarget = std::variant<uint32_t,
                                const DexType*,
                                const DexFieldRef*,
                                const DexMethodRef*,
                                const DexString*>;

// Capture key: block, kind, and either the member id or a pointer to the
// shared target text.
struct XrefKey {
  uint32_t block_id;
  XrefKind kind;
  std::variant<uint32_t, const std::string*> written;
  bool operator==(const XrefKey&) const = default;
};

struct XrefKeyHash {
  size_t operator()(const XrefKey& key) const {
    size_t seed = 0;
    boost::hash_combine(seed, key.block_id);
    boost::hash_combine(seed, static_cast<uint8_t>(key.kind));
    boost::hash_combine(
        seed,
        std::hash<std::variant<uint32_t, const std::string*>>()(key.written));
    return seed;
  }
};

// Whether the export can mark a reference of `kind` unused: its instruction
// puts its value in a move-result-pseudo (XrefRecord::unused).
bool may_be_unused(XrefKind kind) {
  switch (kind) {
  case XrefKind::Sget:
  case XrefKind::Iget:
  case XrefKind::NewInstance:
  case XrefKind::NewArray:
  case XrefKind::CheckCast:
  case XrefKind::InstanceOf:
  case XrefKind::ConstClass:
  case XrefKind::ConstString:
    return true;
  // Every other kind is a call, a field write, a catch type or an array created
  // with its elements: none puts its value in a move-result-pseudo.
  default:
    return false;
  }
}

// The target a member reference names in an xref (XrefRecord has the
// contract).
XrefTarget member_target(
    const IRInstruction* insn,
    const DexMethod* method,
    const UnorderedMap<const DexMethod*, uint32_t>& method_ids,
    const UnorderedMap<const DexField*, uint32_t>& field_ids) {
  if (insn->has_method()) {
    const DexMethodRef* ref = insn->get_method();
    const DexMethod* def = resolve_invoke_method(insn, method);
    if (def == nullptr) {
      return ref;
    }
    if (def->get_code() != nullptr) {
      if (auto it = method_ids.find(def); it != method_ids.end()) {
        return it->second;
      }
    }
    return static_cast<const DexMethodRef*>(def);
  }
  const DexFieldRef* ref = insn->get_field();
  const DexField* def = resolve_field(
      ref, opcode::is_an_sfield_op(insn->opcode()) ? FieldSearch::Static
                                                   : FieldSearch::Instance);
  if (def != nullptr) {
    if (auto it = field_ids.find(def); it != field_ids.end()) {
      return it->second;
    }
  }
  return def != nullptr ? static_cast<const DexFieldRef*>(def) : ref;
}

// The text the export writes for a target without an export id (XrefRecord
// has the contract).
std::string xref_target_text(const XrefTarget& target) {
  if (const auto* type = std::get_if<const DexType*>(&target)) {
    return xref_type_name(*type);
  }
  if (const auto* field = std::get_if<const DexFieldRef*>(&target)) {
    return json_descriptor(show_deobfuscated(*field));
  }
  if (const auto* ref = std::get_if<const DexMethodRef*>(&target)) {
    return json_descriptor(show_deobfuscated(*ref));
  }
  // A string literal, unlike a name, may hold a lone surrogate.
  return mutf8_to_utf8(std::get<const DexString*>(target)->str_copy(),
                       LoneSurrogate::Replace);
}

// A method's references, and the texts of its named ones in their order.
struct CapturedXrefs {
  std::vector<XrefRecord> xrefs;
  std::vector<const std::string*> texts;
};

// The method's references of the kinds `XrefKind` lists (XrefRecord has the
// contract), read from `cfg`, a CFG of the method's code the capture owns:
// Liveness, which runs only when the method makes a reference that can be
// unused, may add an exit block to it. Texts are interned in `names`; a named
// entry's `target` is set once all methods are captured.
CapturedXrefs capture_xrefs(
    cfg::ControlFlowGraph& cfg,
    const DexMethod* method,
    const UnorderedMap<const DexMethod*, uint32_t>& method_ids,
    const UnorderedMap<const DexField*, uint32_t>& field_ids,
    InsertOnlyConcurrentSet<std::string>& names) {
  std::vector<cfg::Block*> blocks = cfg.blocks();
  std::sort(blocks.begin(), blocks.end(),
            [](const cfg::Block* a, const cfg::Block* b) {
              return a->id() < b->id();
            });
  // Each reference in order, with the instruction that makes it (nullptr for a
  // catch type, which is never unused).
  struct Found {
    uint32_t block_id;
    XrefKind kind;
    XrefTarget target;
    const IRInstruction* insn;
  };
  std::vector<Found> found;
  bool any_may_be_unused = false;
  for (cfg::Block* block : blocks) {
    const auto block_id = static_cast<uint32_t>(block->id());
    for (const auto& mie : InstructionIterable(block)) {
      const IRInstruction* insn = mie.insn;
      const auto kind = xref_kind(insn);
      if (!kind) {
        continue;
      }
      XrefTarget target;
      if (insn->has_method() || insn->has_field()) {
        target = member_target(insn, method, method_ids, field_ids);
      } else if (insn->has_type()) {
        target = insn->get_type();
      } else {
        target = insn->get_string();
      }
      any_may_be_unused = any_may_be_unused || may_be_unused(*kind);
      found.push_back(Found{block_id, *kind, target, insn});
    }
    for (const cfg::Edge* e : block->succs()) {
      if (e->type() == cfg::EDGE_THROW &&
          e->throw_info()->catch_type != nullptr) {
        found.push_back(Found{
            block_id, XrefKind::Catch,
            static_cast<const DexType*>(e->throw_info()->catch_type), nullptr});
      }
    }
  }
  UnorderedSet<const IRInstruction*> unused;
  if (any_may_be_unused) {
    unused = unused_results(cfg);
  }
  CapturedXrefs captured;
  auto& xrefs = captured.xrefs;
  UnorderedMap<XrefKey, size_t, XrefKeyHash> position;
  for (const auto& f : found) {
    const bool is_unused = f.insn != nullptr && unused.count(f.insn) != 0;
    const std::string* name = nullptr;
    std::variant<uint32_t, const std::string*> written;
    if (const auto* id = std::get_if<uint32_t>(&f.target)) {
      written = *id;
    } else {
      name = names.insert(xref_target_text(f.target)).first;
      written = name;
    }
    auto [it, inserted] =
        position.emplace(XrefKey{f.block_id, f.kind, written}, xrefs.size());
    if (inserted) {
      const auto* id = std::get_if<uint32_t>(&written);
      xrefs.push_back(XrefRecord{f.block_id, id != nullptr ? *id : 0, f.kind,
                                 id == nullptr, is_unused});
      if (id == nullptr) {
        captured.texts.push_back(name);
      }
    } else {
      // `position` holds only indices of entries already pushed to `xrefs`.
      xrefs[it->second].unused = xrefs[it->second].unused && is_unused;
    }
  }
  // Every method's references stay in memory until the export is written.
  xrefs.shrink_to_fit();
  return captured;
}

} // namespace

void Exporter::capture_pre_lowering(
    DexStoresVector& stores,
    ConfigFiles& conf,
    const baseline_profiles::Dex2oatModel& dex2oat) {
  auto scope = build_class_scope(stores);

  // 1) The class -> "<store>/<dex_index>" map from the finalized InterDex split
  // (dexen are final by the backend), so records can be grouped by dex file.
  UnorderedMap<const DexClass*, std::string> class_dex;
  for (auto& store : stores) {
    const auto& dexen = store.get_dexen();
    for (size_t di = 0; di < dexen.size(); ++di) {
      const std::string tag = store.get_name() + "/" + std::to_string(di);
      for (auto* cls : dexen[di]) {
        class_dex.emplace(cls, tag);
      }
    }
  }

  // Deterministic id assignment (serial, stable order) reused by emit():
  // methods first, then fields (static then instance per class), all in one id
  // space.
  uint32_t next_id = 0;
  for (auto* cls : scope) {
    for (auto* m : cls->get_dmethods()) {
      m_ids.emplace(m, next_id++);
    }
    for (auto* m : cls->get_vmethods()) {
      m_ids.emplace(m, next_id++);
    }
  }
  for (auto* cls : scope) {
    auto it = class_dex.find(cls);
    const std::string dx = it != class_dex.end() ? it->second : std::string();
    for (auto* f : cls->get_sfields()) {
      m_field_ids.emplace(f, next_id);
      m_fields.push_back(FieldRecord{f, next_id++, dx});
    }
    for (auto* f : cls->get_ifields()) {
      m_field_ids.emplace(f, next_id);
      m_fields.push_back(FieldRecord{f, next_id++, dx});
    }
  }

  // Class inheritance edges (deobfuscated super + directly-implemented
  // interfaces). Subclasses/implementors are derived on the read side by
  // inverting these, so only the forward edges are captured here.
  // The build's class frequencies: per class, the percentage of profiled runs
  // of each interaction that loaded it (the class_frequencies config file).
  const auto& class_frequencies = conf.get_class_frequencies();
  if (!class_frequencies.empty()) {
    m_class_frequency_interactions = conf.get_interactions();
  }
  m_classes.reserve(scope.size());
  for (auto* cls : scope) {
    ClassRecord cr;
    cr.name = deobfuscated_type_name(cls->get_type());
    // Input classes carry their DEX file path (ClassRecord::created_by_redex).
    const auto* location = cls->get_location();
    cr.created_by_redex =
        location == nullptr || location->get_file_name().empty();
    if (const auto* key = DexString::get_string(cr.name);
        key != nullptr && !cr.created_by_redex) {
      if (auto it = class_frequencies.find(key);
          it != class_frequencies.end()) {
        std::vector<uint8_t> row = it->second;
        while (!row.empty() && row.back() == 0) {
          row.pop_back();
        }
        cr.frequencies = std::move(row);
      }
    }
    if (auto* super = cls->get_super_class(); super != nullptr) {
      cr.super = deobfuscated_type_name(super);
    }
    for (const auto* intf : *cls->get_interfaces()) {
      cr.interfaces.push_back(deobfuscated_type_name(intf));
    }
    m_classes.push_back(std::move(cr));
  }

  // 2) SourceBlock interaction index -> name (its own index space, distinct
  // from the MethodProfiles interaction ids).
  m_sb_interaction_names.assign(g_redex->num_sb_interaction_indices(),
                                std::string());
  for (auto&& [name, idx] :
       UnorderedIterable(g_redex->get_sb_interaction_indices())) {
    if (idx < m_sb_interaction_names.size()) {
      m_sb_interaction_names[idx] = name;
    }
  }

  // 3) Betamap coldstart rank: position of each real class in the coldstart
  // order. The order list interleaves marker sentinels (dex boundaries, pct-end
  // markers, interaction sections) that are synthetic and do not resolve to a
  // loaded class, so skipping types with no DexClass drops them cleanly.
  UnorderedMap<const DexType*, uint32_t> coldstart_rank;
  {
    uint32_t rank = 0;
    for (const auto& name : conf.get_coldstart_classes()) {
      auto* type = DexType::get_type(name);
      if (type == nullptr || type_class(type) == nullptr) {
        continue;
      }
      coldstart_rank.emplace(type, rank++);
    }
  }

  // Coarse InterDex grouping (lazily built; fetch once before the parallel
  // walk).
  const auto& interdex_groups = conf.get_cls_interdex_groups();
  const bool has_interdex_groups = conf.get_num_interdex_groups() > 0;

  // ART baseline profile (default/driver-input profile), if configured.
  const auto& mp = conf.get_method_profiles();
  for (const auto& interaction : mp.all_interactions()) {
    m_pgo_interactions.push_back(interaction.first);
  }
  // Sort for a deterministic manifest: all_interactions() iteration order is
  // not guaranteed stable across runs (consumers join by name, so order is
  // free).
  std::sort(m_pgo_interactions.begin(), m_pgo_interactions.end());
  m_baseline_available = !conf.get_baseline_profile_configs().empty();
  baseline_profiles::BaselineProfile baseline;
  if (m_baseline_available) {
    baseline =
        baseline_profiles::get_default_baseline_profile(scope, conf, dex2oat);
  }

  // Method -> callers xref. complete_call_graph folds MethodOverrideGraph
  // resolution into the caller edges, so virtual/interface callers are
  // complete.
  auto override_graph = method_override_graph::build_graph(scope);
  const call_graph::CompleteCallers complete_callers(*override_graph, scope);

  // 4) Parallel per-method capture. The CFG was cleared by PassManager before
  // the backend. It is rebuilt on a copy of the code, never on the code
  // itself: building and linearizing a CFG can change the code -- simplify()
  // folds blocks and moves positions, and code laid out some other way, such
  // as switch cases in ascending key order, changes on its first round trip --
  // so a round trip here would change the DEX that ships, and only in builds
  // that emit dexvt. Anchors found in the copy are mapped back to the code's
  // own entries.
  // The file of the position entries that mark gotos in a method's copy.
  const DexString* goto_mark_file = DexString::make_string("dexvt goto mark");
  // The texts of named targets, and each method's in the order of its
  // references, until the texts are numbered below.
  InsertOnlyConcurrentSet<std::string> xref_text_set;
  InsertOnlyConcurrentMap<const DexMethod*, std::vector<const std::string*>>
      xref_texts;
  walk::parallel::code(scope, [&](DexMethod* method, IRCode& code) {
    MethodRecord rec;
    rec.id = m_ids.at(method);

    std::unique_ptr<IRCode> copy;
    UnorderedMap<const MethodItemEntry*, const MethodItemEntry*> to_code;
    // The copy's CFG turns every goto into an edge, so a block whose only DEX
    // in the code is a goto -- an empty loop, `while (true) {}` -- keeps no
    // entry of its own. Each goto's place in the copy is marked with a position
    // entry before the CFG is built; the mark stays in the goto's block and
    // maps back to the code's goto.
    UnorderedMap<const DexPosition*, const MethodItemEntry*> goto_at_mark;
    const cfg::ControlFlowGraph* cfg = nullptr;
    if (code.cfg_built()) {
      cfg = &code.cfg();
    } else {
      copy = std::make_unique<IRCode>(code);
      // The copy holds one entry per entry of the code, in the same order.
      auto it = code.begin();
      for (auto copied = copy->begin(); copied != copy->end(); ++copied) {
        always_assert(it != code.end());
        to_code.emplace(&*copied, &*it);
        if (copied->type == MFLOW_OPCODE &&
            copied->insn->opcode() == OPCODE_GOTO) {
          auto mark = std::make_unique<DexPosition>(goto_mark_file, 0);
          goto_at_mark.emplace(mark.get(), &*it);
          copy->insert_before(copied, std::move(mark));
        }
        ++it;
      }
      always_assert(it == code.end());
      copy->build_cfg();
      cfg = &copy->cfg();
    }
    // Where a block begins in the code itself, given its first DEX-emitting
    // opcode in the code: the first entry after the previous DEX-emitting
    // opcode, skipping load-params (instruction lowering disposes the `this`
    // one). IRCode::sync gives that entry the address of whatever it emits
    // first for the block -- including an instruction it inserts in front of
    // the opcode, such as the nop before a branch to itself, which would put
    // the opcode's own entry one code unit late.
    auto start_in_code =
        [&](const MethodItemEntry* code_op) -> const MethodItemEntry* {
      auto op = code.iterator_to(const_cast<MethodItemEntry&>(*code_op));
      auto start = op;
      while (start != code.begin()) {
        auto prev = std::prev(start);
        if (prev->type == MFLOW_OPCODE &&
            !opcode::is_an_internal(prev->insn->opcode())) {
          break;
        }
        start = prev;
      }
      while (start != op && start->type == MFLOW_OPCODE &&
             opcode::is_a_load_param(start->insn->opcode())) {
        ++start;
      }
      return &*start;
    };
    // The same, given the block's first DEX-emitting opcode in the copy.
    auto block_start_in_code =
        [&](const MethodItemEntry* first_op) -> const MethodItemEntry* {
      return copy == nullptr ? first_op : start_in_code(to_code.at(first_op));
    };
    // The code's goto that branches to itself, among the gotos marked in an
    // instruction-less block of the copy. The CFG keeps such a block only when
    // it loops to itself (simplify removes every other empty block and may
    // move its marks along), so its own goto is the one whose branch target
    // sits right in front of it in the code.
    auto self_goto_in = [&](const cfg::Block* block) -> const MethodItemEntry* {
      for (const auto& mie : *block) {
        if (mie.type != MFLOW_POSITION) {
          continue;
        }
        auto found = goto_at_mark.find(mie.pos.get());
        if (found == goto_at_mark.end()) {
          continue;
        }
        const MethodItemEntry* go = found->second;
        for (auto e = code.iterator_to(const_cast<MethodItemEntry&>(*go));
             e != code.begin();) {
          --e;
          if (e->type == MFLOW_TARGET && e->target->src == go) {
            return go;
          }
          if (e->type == MFLOW_OPCODE &&
              !opcode::is_an_internal(e->insn->opcode())) {
            break;
          }
        }
      }
      return nullptr;
    };

    // Deterministic in-house CFG text (see render_disasm); hotness is captured
    // structurally in rec.blocks rather than double-encoded in the text.
    rec.disasm = render_disasm(*cfg);
    capture_loops(*cfg, &rec);

    UnorderedMap<const MethodItemEntry*, uint32_t> leaders;
    for (auto* block : cfg->blocks()) {
      // Anchor each block that emits DEX in the code (block_start_in_code
      // above). The anchor is a raw MethodItemEntry* of the code, and the sink
      // only compares pointers, so it relies on nothing between here and
      // DexOutput's sync pass disposing an anchored entry. That holds because
      // redex_backend runs instruction_lowering::normalize_cfg before this
      // capture, and instruction lowering then rewrites entries in place and
      // disposes only the `this` load-param, which is never an anchor. A
      // disposed anchor would not crash: a later allocation can reuse its
      // address, which then resolves to a wrong offset.
      //
      // A block whose only DEX in the code is a goto the copy's CFG absorbed
      // into an edge (`while (true) {}`) is anchored on that goto. An entry
      // block of only load-params emits no DEX and gets no anchor.
      const MethodItemEntry* first_op = nullptr;
      for (const auto& mie : *block) {
        if (mie.type == MFLOW_OPCODE &&
            !opcode::is_an_internal(mie.insn->opcode())) {
          first_op = &mie;
          break;
        }
      }
      if (first_op != nullptr) {
        leaders.emplace(block_start_in_code(first_op),
                        static_cast<uint32_t>(block->id()));
      } else if (const auto* go = self_goto_in(block); go != nullptr) {
        leaders.emplace(start_in_code(go), static_cast<uint32_t>(block->id()));
      }
      // Source-blocked blocks additionally carry hotness.
      const auto* sb = source_blocks::get_first_source_block(block);
      if (sb == nullptr) {
        continue;
      }
      for (size_t i = 0; i < sb->vals_size; ++i) {
        auto val = sb->get_val(i);
        auto appear = sb->get_appear100(i);
        float v = val ? *val : 0.f;
        float a = appear ? *appear : 0.f;
        if (v == 0.f && a == 0.f) {
          continue; // sparse: omit the default (0,0) sample
        }
        rec.blocks.push_back(BlockHotness{static_cast<uint32_t>(block->id()),
                                          static_cast<uint32_t>(i), v, a});
      }
    }
    if (!leaders.empty()) {
      block_offset_sink::set_leaders(method, std::move(leaders));
    }

    for (const auto& interaction : mp.all_interactions()) {
      const std::string& interaction_id = interaction.first;
      auto stat = mp.get_method_stat(interaction_id, method);
      if (!stat) {
        continue;
      }
      rec.pgo.push_back(MethodPgoStat{interaction_id, stat->appear_percent,
                                      stat->call_count, stat->order_percent});
    }

    auto* cls_type = method->get_class();
    if (auto it = coldstart_rank.find(cls_type); it != coldstart_rank.end()) {
      rec.betamap_rank = static_cast<int64_t>(it->second);
    }
    if (has_interdex_groups) {
      if (auto it = interdex_groups.find(cls_type);
          it != interdex_groups.end()) {
        rec.interdex_group = static_cast<int64_t>(it->second);
      }
    }
    if (auto it = baseline.methods.find(method); it != baseline.methods.end()) {
      rec.baseline_hot = it->second.hot;
      rec.baseline_startup = it->second.startup;
      rec.baseline_post_startup = it->second.post_startup;
    }

    const auto callers = complete_callers.get_callers(method);
    std::vector<uint32_t> caller_ids;
    caller_ids.reserve(callers.size());
    for (const auto* caller : UnorderedIterable(callers)) {
      if (auto it = m_ids.find(caller); it != m_ids.end()) {
        caller_ids.push_back(it->second);
      }
    }
    if (!caller_ids.empty()) {
      std::sort(caller_ids.begin(), caller_ids.end());
      rec.callers = m_caller_sets.insert(std::move(caller_ids)).first;
    }

    if (auto* dcls = type_class(cls_type); dcls != nullptr) {
      if (auto it = class_dex.find(dcls); it != class_dex.end()) {
        rec.dex = it->second;
      }
    }

    // Last: run this on a CFG the exporter owns. If the method owns the
    // original CFG, deep-copy it to keep the disassembly's block ids.
    std::unique_ptr<IRCode> xref_copy;
    if (copy == nullptr) {
      xref_copy = std::make_unique<IRCode>(code);
    }
    auto captured =
        capture_xrefs(copy != nullptr ? copy->cfg() : xref_copy->cfg(), method,
                      m_ids, m_field_ids, xref_text_set);
    rec.xrefs = std::move(captured.xrefs);
    xref_texts.emplace(method, std::move(captured.texts));

    m_records.emplace(method, std::move(rec));
  });

  // Give each named target its text's position in the manifest's
  // `xref_names`, numbering the texts at first use in method-id order; the
  // order makes the positions deterministic.
  std::vector<const DexMethod*> by_id;
  by_id.reserve(m_records.size());
  for (auto&& entry : UnorderedIterable(m_records)) {
    by_id.push_back(entry.first);
  }
  std::sort(by_id.begin(), by_id.end(),
            [this](const DexMethod* a, const DexMethod* b) {
              return m_records.at_unsafe(a).id < m_records.at_unsafe(b).id;
            });
  UnorderedMap<const std::string*, uint32_t> text_positions;
  for (const DexMethod* method : by_id) {
    auto text = xref_texts.at_unsafe(method).begin();
    for (auto& x : m_records.at_unsafe(method).xrefs) {
      if (!x.named) {
        continue;
      }
      auto [it, inserted] = text_positions.emplace(
          *text++, static_cast<uint32_t>(m_xref_names.size()));
      if (inserted) {
        m_xref_names.push_back(*it->first);
      }
      x.target = it->second;
    }
  }

  // Enable the block-offset sink so IRCode::sync (driven later by DexOutput)
  // records each SourceBlock's final code-unit offset; emit() drains it.
  block_offset_sink::enable();

  TRACE(MAIN,
        1,
        "[dexvt] pre-lowering captured %zu methods (%zu SB interactions)",
        m_records.size(),
        m_sb_interaction_names.size());
}

void Exporter::emit(ConfigFiles& conf,
                    const enhanced_dex_stats_t& output_totals,
                    const UnorderedMap<DexMethod*, uint64_t>* method_to_id) {
  const std::string path = conf.metafile("redex-dexvt.ndjson");
  std::ofstream ofs(path);
  always_assert_log(ofs.is_open(), "dexvt: failed to open %s for writing",
                    path.c_str());

  Json::StreamWriterBuilder builder;
  builder["indentation"] = "";
  // Hotness/PGO floats (SourceBlock val/appear, MethodProfiles percents) carry
  // ~15 meaningless digits; 7 significant figures is well beyond real precision
  // and cuts ~17-char literals to ~5. Ints (ids, sizes, access) are unaffected.
  builder["precision"] = JsonWriter::kRealPrecision;
  builder["precisionType"] = "significant";
  auto writer = std::unique_ptr<Json::StreamWriter>(builder.newStreamWriter());

  // Join-key validation: the pre-lowering capture and the post-lowering sizes
  // are joined by the interned DexMethod*. Every sized method must have a
  // captured id, otherwise identity drifted across lowering and records would
  // mis-associate sizes with bodies.
  size_t sized_without_id = 0;
  for (auto&& entry : UnorderedIterable(output_totals.method_size)) {
    if (m_ids.find(entry.first) == m_ids.end()) {
      ++sized_without_id;
    }
  }
  // Degrade, don't abort: --emit-dexvt is an opt-in diagnostic, so a method
  // that appeared after capture (identity drift) just loses its size in the
  // artifact rather than crashing the whole redex build. Expected to be 0 today
  // (capture runs after PassManager, before instruction_lowering).
  if (sized_without_id != 0) {
    TRACE(MAIN, 1,
          "[dexvt] %zu post-lowering sized methods had no captured id "
          "(DexMethod* join key drifted across lowering); sizes omitted",
          sized_without_id);
  }
  if (!m_records.empty() && output_totals.method_size.empty()) {
    // Degrade, don't abort (see above): emit the artifact without sizes rather
    // than crashing the build for an opt-in diagnostic.
    TRACE(MAIN, 1,
          "[dexvt] no per-method sizes captured for %zu records; sizes omitted",
          m_records.size());
  }

  // Deterministic order by the stable id (reproducible / diffable output).
  // Built before the manifest so the interned caller-set count is known when it
  // is written.
  std::vector<const DexMethod*> order;
  order.reserve(m_records.size());
  for (auto&& entry : UnorderedIterable(m_records)) {
    order.push_back(entry.first);
  }
  std::sort(order.begin(), order.end(),
            [this](const DexMethod* a, const DexMethod* b) {
              return m_ids.at(a) < m_ids.at(b);
            });

  // Intern caller-sets: the override-resolved call graph emits O(overrides x
  // callsites) IDENTICAL caller lists, so store each distinct (already
  // sorted+unique) list once in redex-dexvt.callersets.tsv and reference it by
  // a dense set_id. First-seen over the id-sorted `order` makes the set_ids
  // deterministic.
  UnorderedMap<const std::vector<uint32_t>*, uint32_t> caller_set_ids;
  std::vector<const std::vector<uint32_t>*> sets_by_id;
  for (const DexMethod* method : order) {
    const MethodRecord& rec = m_records.at_unsafe(method);
    if (rec.callers == nullptr) {
      continue;
    }
    auto [it, inserted] = caller_set_ids.emplace(
        rec.callers, static_cast<uint32_t>(sets_by_id.size()));
    if (inserted) {
      sets_by_id.push_back(rec.callers);
    }
  }

  const LineMapKeys line_map_keys = split_line_map_keys(
      order, method_to_id, [this](const DexMethod* m) -> const std::string& {
        return m_records.at_unsafe(m).dex;
      });

  // Manifest (first line): schema + the SourceBlock interaction index->name map
  // so consumers can label the blocks[] columns.
  Json::Value manifest;
  manifest["record"] = "manifest";
  // This is the on-disk EXPORT format version, independent of the derived
  // SQLite catalog's `sqlite._USER_VERSION` -- the two count separately and are
  // expected to differ (see facebook/dexvt/ARCHITECTURE.md). v11 adds
  // per-method `dex_insns_size`, the encoded instruction count beside
  // `code_item_size`; v10 adds per-method `dex_method_idx` and the manifest's
  // `dex_signatures` (the line maps' method key); v9 adds per-method `loops`
  // and `block_loop`; v8 carries block_offsets for every block with code, entry
  // block included, so a block's three levels slice to the same region; v7 and
  // v6 carry them for a narrower set of blocks; v5 adds kind:"class" records
  // (super + interfaces); v4 interns caller lists into callersets.tsv,
  // referenced per method via caller_set.
  manifest["schema_version"] = 11;
  manifest["method_count"] = static_cast<Json::UInt64>(m_records.size());
  manifest["field_count"] = static_cast<Json::UInt64>(m_fields.size());
  manifest["class_count"] = static_cast<Json::UInt64>(m_classes.size());
  manifest["callerset_count"] = static_cast<Json::UInt64>(sets_by_id.size());
  Json::Value sb_interactions(Json::arrayValue);
  for (const auto& name : m_sb_interaction_names) {
    sb_interactions.append(name);
  }
  manifest["sb_interactions"] = sb_interactions;
  Json::Value pgo_interactions(Json::arrayValue);
  for (const auto& id : m_pgo_interactions) {
    pgo_interactions.append(id);
  }
  manifest["pgo_interactions"] = pgo_interactions;
  manifest["proguard_map"] =
      conf.get_json_config().get("proguard_map", std::string());
  manifest["callgraph"] = "complete";
  Json::Value xref_kinds(Json::arrayValue);
  for (const auto name : kXrefKindNames) {
    xref_kinds.append(std::string(name));
  }
  manifest["xref_kinds"] = xref_kinds;
  // Version 2 writes each name a reference targets once, in `xref_names`.
  manifest["features"]["xrefs"] = 2;
  Json::Value xref_names(Json::arrayValue);
  for (const std::string& name : m_xref_names) {
    xref_names.append(name);
  }
  manifest["xref_names"] = xref_names;
  if (!m_class_frequency_interactions.empty()) {
    Json::Value interactions(Json::arrayValue);
    for (const auto& name : m_class_frequency_interactions) {
      interactions.append(name);
    }
    manifest["class_frequency_interactions"] = interactions;
    // The catalog reader requires `class_frequencies` format version 2: when
    // the feature is present, every class Redex created has a
    // `created_by_redex` mark.
    manifest["features"]["class_frequencies"] = 2;
  }
  manifest["baseline_available"] = m_baseline_available;
  // Method-profile resolution health (raw counts; size() and unresolved_size()
  // have different denominators, so do not divide them). Low unresolved => the
  // profile<->dex join landed.
  const auto& mp = conf.get_method_profiles();
  manifest["pgo_resolved"] = static_cast<Json::UInt64>(mp.size());
  manifest["pgo_unresolved"] = static_cast<Json::UInt64>(mp.unresolved_size());
  if (!line_map_keys.dex_signatures.empty()) {
    Json::Value signatures(Json::objectValue);
    for (const auto& [dex, signature] : line_map_keys.dex_signatures) {
      signatures[dex] = static_cast<Json::UInt>(signature);
    }
    manifest["dex_signatures"] = signatures;
  }
  writer->write(manifest, &ofs);
  ofs << "\n";

  // Skeleton entries (one per method, id-sorted) drive the O(1) seek sidecar
  // and the line-addressable ctags skeleton written after the body loop.
  struct SkelEntry {
    uint32_t id;
    uint64_t byte_off; // offset of the body record within the NDJSON
    uint64_t code_item_size;
    std::string obf; // precomputed, tsv-safe -- works for methods and fields
    std::string deobf_class;
    std::string deobf_member;
    char kind; // 'm' method, 'f' field
  };
  std::vector<SkelEntry> skeleton;
  skeleton.reserve(order.size() + m_fields.size());

  // Each method's line is formatted in parallel, a batch at a time so only one
  // batch of lines is held, then written in id order: the output is the one a
  // serial loop would write. A line is written straight into its batch slot,
  // members in key order (JsonWriter).
  struct FormattedMethod {
    std::string line;
    uint64_t code_item_size{0};
    std::string obf;
    std::string deobf_class;
    std::string deobf_member;
  };
  auto format_method = [&](const DexMethod* method, FormattedMethod& out) {
    const MethodRecord& rec = m_records.at_unsafe(method);
    // The canonical cross-artifact join key, then the display names.
    const std::string obfuscated_name = json_descriptor(show(method));
    const std::string method_name = json_descriptor(
        bare_method(method->get_deobfuscated_name_or_empty_copy()));
    const std::string class_name =
        json_descriptor(deobfuscated_type_name(method->get_class()));
    JsonWriter w(out.line);
    w.begin_object();
    w.key("access");
    w.uint(method->get_access());
    if (rec.baseline_hot || rec.baseline_startup || rec.baseline_post_startup) {
      w.key("baseline");
      w.begin_object();
      w.key("hot");
      w.boolean(rec.baseline_hot);
      w.key("post_startup");
      w.boolean(rec.baseline_post_startup);
      w.key("startup");
      w.boolean(rec.baseline_startup);
      w.end_object();
    }
    if (rec.betamap_rank >= 0) {
      w.key("betamap_rank");
      w.int64(rec.betamap_rank);
    }
    if (!rec.loops.empty()) {
      w.key("block_loop");
      w.begin_array();
      for (const auto& [blk, loop_id] : rec.block_loop) {
        w.begin_array();
        w.uint(blk);
        w.uint(loop_id);
        w.end_array();
      }
      w.end_array();
    }
    // block_offsets: [blk, start_code_unit] for EVERY cfg block. The
    // BlockOffsetSink resolved each block's first-MethodItemEntry anchor
    // (registered pre-lowering) to its final code-unit offset during
    // IRCode::sync, so every block -- source-blocked or not -- is addressable
    // by its shipped-DEX offset and its three levels (IR/true-DEX/native) slice
    // to exactly the same region. Sorted by (offset, blk) to match the read
    // side. Empty unless a sync pass ran under the enabled sink (the real
    // backend, or a driving test).
    if (const auto* offs = block_offset_sink::get(method);
        offs != nullptr && !offs->empty()) {
      std::vector<std::pair<uint32_t, uint32_t>> sorted(offs->begin(),
                                                        offs->end());
      std::sort(sorted.begin(), sorted.end(), [](const auto& a, const auto& b) {
        return a.second != b.second ? a.second < b.second : a.first < b.first;
      });
      w.key("block_offsets");
      w.begin_array();
      for (const auto& [blk, off] : sorted) {
        w.begin_array();
        w.uint(blk);
        w.uint(off);
        w.end_array();
      }
      w.end_array();
    }
    if (!rec.blocks.empty()) {
      // Columnar (struct-of-arrays): the 4 keys are spelled once per method
      // instead of once per sample, and `ix` is the SourceBlock interaction
      // index (resolve via manifest `sb_interactions`) rather than the name
      // re-spelled every sample.
      w.key("blocks");
      w.begin_object();
      w.key("a100");
      w.begin_array();
      for (const auto& b : rec.blocks) {
        w.real(b.appear100);
      }
      w.end_array();
      w.key("blk");
      w.begin_array();
      for (const auto& b : rec.blocks) {
        w.uint(b.block_id);
      }
      w.end_array();
      w.key("ix");
      w.begin_array();
      for (const auto& b : rec.blocks) {
        w.uint(b.interaction_idx);
      }
      w.end_array();
      w.key("val");
      w.begin_array();
      for (const auto& b : rec.blocks) {
        w.real(b.val);
      }
      w.end_array();
      w.end_object();
    }
    if (rec.callers != nullptr) {
      // Reference the interned caller set (caller lists are often huge and
      // shared). Empty sets omit the field entirely.
      w.key("caller_set");
      w.uint(caller_set_ids.at(rec.callers));
    }
    w.key("class");
    w.string(class_name);
    if (auto it = output_totals.method_size.find(method);
        it != output_totals.method_size.end()) {
      w.key("code_item_size");
      w.uint(it->second);
      out.code_item_size = it->second;
    }
    if (!rec.dex.empty()) {
      w.key("dex");
      w.string(rec.dex);
    }
    if (auto it = output_totals.method_insns_size.find(method);
        it != output_totals.method_insns_size.end()) {
      w.key("dex_insns_size");
      w.uint(it->second);
    }
    if (auto it = line_map_keys.dex_method_idx.find(method);
        it != line_map_keys.dex_method_idx.end()) {
      w.key("dex_method_idx");
      w.uint(it->second);
    }
    if (!rec.disasm.empty()) {
      w.key("disasm");
      w.string(rec.disasm);
    }
    w.key("id");
    w.uint(rec.id);
    if (rec.interdex_group >= 0) {
      w.key("interdex_group");
      w.int64(rec.interdex_group);
    }
    w.key("kind");
    w.string("method");
    if (!rec.loops.empty()) {
      // Columnar like `blocks`: loop i is (header[i], parent[i]), the parent
      // null for an outermost loop. Depth and loop sizes follow from these and
      // block_loop, so the read side derives them instead of the artifact
      // carrying a second copy that could disagree.
      w.key("loops");
      w.begin_object();
      w.key("header");
      w.begin_array();
      for (const auto& loop : rec.loops) {
        w.uint(loop.header_blk);
      }
      w.end_array();
      w.key("parent");
      w.begin_array();
      for (const auto& loop : rec.loops) {
        if (loop.parent < 0) {
          w.null();
        } else {
          w.uint(static_cast<uint32_t>(loop.parent));
        }
      }
      w.end_array();
      w.end_object();
    }
    w.key("method");
    w.string(method_name);
    w.key("obfuscated_name");
    w.string(obfuscated_name);
    if (!rec.pgo.empty()) {
      // By interaction; for an interaction listed twice, the later entry.
      std::map<std::string_view, const MethodPgoStat*> by_interaction;
      for (const auto& p : rec.pgo) {
        by_interaction[p.interaction] = &p;
      }
      w.key("pgo");
      w.begin_object();
      for (const auto& [interaction, p] : by_interaction) {
        w.key(interaction);
        w.begin_object();
        w.key("appear_pct");
        w.real(p->appear_percent);
        w.key("call_count");
        w.real(p->call_count);
        w.key("order_pct");
        w.real(p->order_percent);
        w.end_object();
      }
      w.end_object();
    }
    if (!rec.xrefs.empty()) {
      // Columnar like `blocks`: xref i is (blk[i], kind[i], ref[i]); `kind` is
      // a position in the manifest's `xref_kinds`, `ref` an export id, or
      // -(1 + n) for the name at position n of the manifest's `xref_names`,
      // and `unused` lists the i whose value is never read. Capture already
      // made the entries distinct by what the export writes.
      w.key("xrefs");
      w.begin_object();
      w.key("blk");
      w.begin_array();
      for (const auto& x : rec.xrefs) {
        w.uint(x.block_id);
      }
      w.end_array();
      w.key("kind");
      w.begin_array();
      for (const auto& x : rec.xrefs) {
        w.uint(static_cast<uint8_t>(x.kind));
      }
      w.end_array();
      w.key("ref");
      w.begin_array();
      for (const auto& x : rec.xrefs) {
        if (x.named) {
          w.int64(-1 - static_cast<int64_t>(x.target));
        } else {
          w.uint(x.target);
        }
      }
      w.end_array();
      // Sparse: the positions of the entries whose value is never read.
      if (std::any_of(rec.xrefs.begin(), rec.xrefs.end(),
                      [](const XrefRecord& x) { return x.unused; })) {
        w.key("unused");
        w.begin_array();
        for (size_t i = 0; i < rec.xrefs.size(); ++i) {
          if (rec.xrefs[i].unused) {
            w.uint(i);
          }
        }
        w.end_array();
      }
      w.end_object();
    }
    w.end_object();
    out.obf = tsv_safe(obfuscated_name);
    out.deobf_class = tsv_safe(class_name);
    out.deobf_member = tsv_safe(method_name);
  };
  constexpr size_t kEmitBatch = 1 << 14;
  // Workers format each record straight into a string, without a JSON tree.
  // The worker count limits how many records are formatted at once, which
  // reduces the memory the allocator keeps for the workers' freed buffers, at
  // a small cost in emit time.
  constexpr size_t kEmitWorkers = 16;
  for (size_t begin = 0; begin < order.size(); begin += kEmitBatch) {
    const size_t n = std::min(kEmitBatch, order.size() - begin);
    auto batch = workqueue_map<FormattedMethod>(
        n,
        [&](size_t i, FormattedMethod& out) {
          format_method(order[begin + i], out);
        },
        std::min(kEmitWorkers, redex_parallel::default_num_threads()));
    // `batch` has `n` entries: `workqueue_map` returns one per index.
    for (size_t i = 0; i < n; ++i) {
      // Record this body record's byte offset for the O(1) seek sidecar.
      const uint64_t byte_off = static_cast<uint64_t>(ofs.tellp());
      ofs << batch[i].line << "\n";
      skeleton.push_back(SkelEntry{m_records.at_unsafe(order[begin + i]).id,
                                   byte_off, batch[i].code_item_size,
                                   std::move(batch[i].obf),
                                   std::move(batch[i].deobf_class),
                                   std::move(batch[i].deobf_member), 'm'});
    }
  }

  // Field records (kind:"field"): fields have no code, so no
  // size/disasm/blocks/ pgo/callers. Emitted after methods (their ids follow
  // the method id space) so the skeleton stays id-ascending.
  for (const FieldRecord& fr : m_fields) {
    Json::Value r;
    r["id"] = static_cast<Json::UInt>(fr.id);
    r["kind"] = "field";
    r["obfuscated_name"] = json_descriptor(show(fr.field));
    r["class"] = json_descriptor(deobfuscated_type_name(fr.field->get_class()));
    r["field"] = json_descriptor(
        bare_method(fr.field->get_deobfuscated_name_or_empty()));
    r["access"] = static_cast<Json::UInt>(fr.field->get_access());
    if (!fr.dex.empty()) {
      r["dex"] = fr.dex;
    }
    const uint64_t byte_off = static_cast<uint64_t>(ofs.tellp());
    writer->write(r, &ofs);
    ofs << "\n";
    skeleton.push_back(SkelEntry{
        fr.id, byte_off, 0, tsv_safe(r["obfuscated_name"].asString()),
        tsv_safe(r["class"].asString()), tsv_safe(r["field"].asString()), 'f'});
  }

  // Class records (kind:"class") carry inheritance edges (super + interfaces)
  // and may carry a class-frequency row or a mark that Redex created the
  // class; no code/size, so they are not in the skeleton. Empty
  // super/interfaces are omitted; the read side derives subclasses/implementors
  // by inverting these.
  for (const ClassRecord& cr : m_classes) {
    Json::Value r;
    r["kind"] = "class";
    r["class"] = json_descriptor(cr.name);
    if (!cr.super.empty()) {
      r["super"] = json_descriptor(cr.super);
    }
    if (!cr.interfaces.empty()) {
      Json::Value intfs(Json::arrayValue);
      for (const auto& i : cr.interfaces) {
        intfs.append(json_descriptor(i));
      }
      r["interfaces"] = intfs;
    }
    if (cr.created_by_redex && !m_class_frequency_interactions.empty()) {
      r["created_by_redex"] = true;
    }
    if (cr.frequencies) {
      Json::Value frequencies(Json::arrayValue);
      for (const auto pct : *cr.frequencies) {
        frequencies.append(static_cast<Json::UInt>(pct));
      }
      r["frequencies"] = frequencies;
    }
    writer->write(r, &ofs);
    ofs << "\n";
  }

  // A line-addressable skeleton (one method/line; the 1-based line
  // number is the ctags address -- ctags cannot address by byte offset), a
  // byte-offset sidecar (id -> NDJSON offset + skeleton line) for the mmap/seek
  // path, and a universal-ctags file targeting the skeleton.
  const std::string skeleton_name = "redex-dexvt.skeleton.tsv";
  {
    std::ofstream skel(conf.metafile(skeleton_name));
    std::ofstream side(conf.metafile("redex-dexvt.sidecar.tsv"));
    std::ofstream tags(conf.metafile("redex-dexvt.tags"));
    always_assert_log(
        skel.is_open() && side.is_open() && tags.is_open(),
        "dexvt: failed to open skeleton/sidecar/tags for writing");
    tags << "!_TAG_FILE_FORMAT\t2\t/extended format/\n";
    tags << "!_TAG_FILE_SORTED\t0\t/0=unsorted,1=sorted/\n";
    for (size_t i = 0; i < skeleton.size(); ++i) {
      const auto& e = skeleton[i];
      const uint32_t skel_line = static_cast<uint32_t>(i + 1);
      skel << e.id << '\t' << e.obf << '\t' << e.deobf_class << '\t'
           << e.deobf_member << '\t' << e.code_item_size << '\n';
      side << e.id << '\t' << e.byte_off << '\t' << skel_line << '\n';
      // Every entity gets a ctags entry (fall back to the obfuscated name when
      // there is no deobfuscated name -- synthetic/unrenamed), so the tag count
      // equals the record count and the reader can navigate to all of them.
      // tsv_safe already stripped any TAB. kind: 'm' method, 'f' field.
      const std::string& tag_name =
          e.deobf_member.empty() ? e.obf : e.deobf_member;
      tags << tag_name << '\t' << skeleton_name << '\t' << skel_line
           << ";\"\tkind:" << e.kind << "\tclass:" << e.deobf_class << '\n';
    }
  }

  // Caller-set sidecar: one line per distinct set, `set_id<TAB>comma,ids` in
  // artifact (sorted+unique) order. Uncompressed at rest so the pure-stdlib
  // reader can line-seek it. Empty sets never consume a set_id (methods omit
  // `caller_set`).
  {
    std::ofstream cs(conf.metafile("redex-dexvt.callersets.tsv"));
    always_assert_log(cs.is_open(),
                      "dexvt: failed to open callersets for writing");
    for (size_t sid = 0; sid < sets_by_id.size(); ++sid) {
      cs << sid << '\t';
      const auto& ids = *sets_by_id[sid];
      for (size_t j = 0; j < ids.size(); ++j) {
        if (j != 0) {
          cs << ',';
        }
        cs << ids[j];
      }
      cs << '\n';
    }
  }

  TRACE(
      MAIN,
      1,
      "[dexvt] wrote %s (%zu methods, %zu fields, %zu caller-sets, %zu method "
      "sizes)",
      path.c_str(),
      m_records.size(),
      m_fields.size(),
      sets_by_id.size(),
      output_totals.method_size.size());

  // Drop the (whole-app-sized) recorded offsets now they are emitted, and
  // disable the sink so any later IRCode::sync in the process is a no-op.
  block_offset_sink::clear();
}

} // namespace dexvt
