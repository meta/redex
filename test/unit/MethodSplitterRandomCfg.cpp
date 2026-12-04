/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "MethodSplitterRandomCfg.h"

#include <algorithm>
#include <array>
#include <optional>
#include <sstream>
#include <string>
#include <vector>

#include "Debug.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "IROpcode.h"
#include "MethodSplitterTestFixture.h"
#include "TypeUtil.h"

namespace method_splitting_test {

namespace {

// splitmix64. Deterministic in the seed and stateless apart from `m_state`, so
// a failing shape reproduces from its seed on any machine.
class Rng {
 public:
  explicit Rng(uint64_t seed) : m_state(seed + 0x9e3779b97f4a7c15ULL) {}
  uint64_t next() {
    uint64_t x = (m_state += 0x9e3779b97f4a7c15ULL);
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
  }
  uint32_t below(uint32_t n) { return n == 0 ? 0 : (uint32_t)(next() % n); }
  bool percent(uint32_t p) { return below(100) < p; }

 private:
  uint64_t m_state;
};

// Fixed register assignment. Every register is defined before any path reads
// it: in the entry block, or, for a loop counter, immediately before its loop.
// An undefined read would abort reaching-definitions, and that abort looks
// nothing like the generator bug that caused it.
constexpr std::string_view kParamReg = "v0"; // int param, branch condition
// What every write stores when `value_pools` is off.
constexpr std::string_view kValueReg = "v1";
constexpr std::string_view kOneReg = "v2"; // constant 1, loop decrement
constexpr std::string_view kExcReg = "v3"; // move-exception destination
// The constructed object. It is deliberately not defined in the entry block.
// A `new-instance` writes it, and only the instructions right after it read
// it: its `<init>`, then a `sput-object` or a `move-object` into an object pool
// register. So every read follows the write on every path. Seeding it with a
// `const 0` in the entry block would make it meet zero at every join, which is
// a different shape from the one being generated.
constexpr std::string_view kObjReg = "v4";
constexpr uint32_t kFirstLoopReg = 5; // loop counters, one per nesting level

// The value pools (`RandomCfgFeatures::value_pools`). Each register holds one
// type for the whole method and is defined in the entry block, so every path
// reaches every read with a definition of the read's type, and a join can never
// merge two types into a conflict. Their numbers lie above every loop counter
// register (the generator asserts that for its `max_depth`).
enum class Pool { Int, Boolean, Char, Object, Wide };
struct PoolReg {
  Pool pool;
  uint32_t reg;
};
constexpr auto kPoolRegs = std::to_array<PoolReg>({
    {Pool::Int, 20},
    {Pool::Int, 21},
    {Pool::Int, 22},
    {Pool::Boolean, 23},
    {Pool::Char, 24},
    {Pool::Object, 25},
    {Pool::Object, 26},
    {Pool::Wide, 28}, // v28/v29
    {Pool::Wide, 30}, // v30/v31
});
constexpr size_t kPoolRegCount = kPoolRegs.size();

// The `superclass_init` classes (`randomCfgClasses`).
constexpr std::string_view kBaseClass = "LRandomCfgBase;";
constexpr std::string_view kSubClass = "LRandomCfgSub;";
// The `superclass_init` object, and the argument of its superclass's `<init>`,
// above every pool register. Like `kObjReg`, the object register is written
// by the `new-instance` and read only by the `<init>` and the store after it.
// It is not `kObjReg` itself: the code that picks the argument may redefine an
// object pool register, which constructs in `kObjReg`.
constexpr std::string_view kSubObjReg = "v32";
constexpr std::string_view kSuperArgReg = "v33";

class Generator {
 public:
  explicit Generator(const RandomCfgSpec& spec)
      : m_spec(spec),
        m_rng(spec.seed),
        m_super_rng(spec.seed ^ 0x5bd1e9955bd1e995ULL) {
    always_assert_log(!spec.features.condition_pools ||
                          spec.features.value_pools,
                      "condition_pools requires value_pools");
    always_assert_log(!spec.features.superclass_init ||
                          spec.features.object_construction,
                      "superclass_init requires object_construction");
    // One loop counter per nesting level, below the first pool register.
    always_assert_log(kFirstLoopReg + spec.max_depth <= kPoolRegs.front().reg,
                      "max_depth %u lets loop counters reach the pools",
                      spec.max_depth);
  }

  RandomCfg run() {
    m_oss << "(\n";
    // load-param must precede everything, including the entry block's
    // .src_block directive.
    m_oss << "  (load-param " << kParamReg << ")\n";
    // The entry is always hot: a cold region only becomes a candidate when a
    // hot block feeds it, so a cold entry would make most shapes vacuous.
    open_block(/* hot */ true);
    insn("(const " + std::string(kValueReg) + " 0)");
    insn("(const " + std::string(kOneReg) + " 1)");
    if (m_spec.features.value_pools) {
      for (const auto& pr : kPoolRegs) {
        gen_initial_def(pr);
      }
    }

    m_shape = gen_body(m_spec.max_depth);

    insn("(return-void)");
    m_oss << ")\n";

    RandomCfg out;
    out.code = m_oss.str();
    out.markers = std::move(m_markers);
    out.shape = std::move(m_shape);
    out.seed = m_spec.seed;
    return out;
  }

 private:
  // --- emission -----------------------------------------------------------
  //
  // A `.src_block` must be the first thing in a block, and a block starts at
  // more places than a label: after any branch, after a goto, at each
  // try/catch boundary, and inside a try range after every instruction that
  // may throw. Emitting `.src_block`s by hand in each construct is
  // error-prone: a block without one has no hotness at all, and region
  // discovery reads it as cold. Instead every construct that ends a block
  // sets `m_pending_block`, and the next instruction opens a new block with
  // its own `.src_block`.

  void open_block(bool hot) {
    m_oss << "  (.src_block \"LFoo;.bar:(I)V\" " << m_next_src_block++ << " "
          << (hot ? kHotWeights : kColdWeights) << ")\n";
    m_pending_block = false;
    m_continues_run = false;
    m_hot = hot;
  }

  // A block that continues a straight run keeps the run's hotness, as a
  // profile gives it: its code runs whenever the code before it does, unless
  // that code throws. Any other block draws its own.
  void open_pending_block() {
    if (m_pending_hot) {
      const bool hot = *m_pending_hot;
      m_pending_hot.reset();
      open_block(hot);
      return;
    }
    open_block(m_continues_run ? m_hot
                               : !m_rng.percent(m_spec.features.cold_percent));
  }

  static IROpcode opcode_of(const std::string& s) {
    always_assert_log(s.size() > 1 && s[0] == '(', "not an instruction: %s",
                      s.c_str());
    auto op = assembler::find_opcode(s.substr(1, s.find_first_of(" )") - 1));
    always_assert_log(op.has_value(), "unknown opcode in %s", s.c_str());
    return *op;
  }

  void insn(const std::string& s) {
    const auto op = opcode_of(s);
    // A `move-result` must directly follow the instruction whose result it
    // reads, so when that instruction ended the block, the new block's
    // `.src_block` comes after the `move-result`.
    const bool reads_result = opcode::is_move_result_any(op);
    if (m_pending_block && !reads_result) {
      open_pending_block();
    }
    m_oss << "  " << s << "\n";
    if (m_pending_block && reads_result) {
      open_pending_block();
    }
    // Inside a try range, the CFG ends a block after every instruction that
    // may throw (`sput`, `invoke`, `new-instance`, `const-string`), as it does
    // for real input.
    if (m_in_try_range && opcode::may_throw(op)) {
      m_pending_block = true;
      m_continues_run = true;
    }
  }

  // Ends the block at a construct of the grammar: the next block draws its
  // own hotness.
  void end_block() {
    m_pending_block = true;
    m_continues_run = false;
  }

  // An instruction after which control leaves this block.
  void terminator(const std::string& s) {
    insn(s);
    end_block();
  }

  void label(const std::string& l) {
    m_oss << "  (:" << l << ")\n";
    end_block();
  }

  void case_label(const std::string& l, uint32_t key) {
    m_oss << "  (:" << l << " " << key << ")\n";
    end_block();
  }

  void directive(const std::string& d) {
    m_oss << "  " << d << "\n";
    end_block();
  }

  // Gives the block where a construct's paths meet again an instruction that is
  // not a terminator. Such a block whose only instruction is a terminator gets
  // merged away by `normalize_cfg_for_splitting`, destroying the shape that was
  // generated.
  void rejoin_filler() { insn(nonMergeableRejoin()); }

  std::string fresh(std::string_view kind) {
    return std::string(kind) + std::to_string(m_next_label++);
  }

  // --- grammar ------------------------------------------------------------

  std::string gen_body(uint32_t depth) {
    uint32_t n = 1 + m_rng.below(m_spec.max_stmts);
    std::string shape;
    for (uint32_t i = 0; i < n; ++i) {
      if (i > 0) {
        shape += ",";
      }
      shape += gen_stmt(depth);
    }
    return n > 1 ? "[" + shape + "]" : shape;
  }

  std::string gen_stmt(uint32_t depth) {
    if (m_markers.size() >= m_spec.max_instructions) {
      depth = 0;
    }
    std::vector<uint32_t> allowed{0}; // straight is always available
    if (depth > 0) {
      const auto& f = m_spec.features;
      if (f.ifs) {
        allowed.push_back(1);
      }
      if (f.loops) {
        allowed.push_back(2);
      }
      if (f.switches) {
        allowed.push_back(3);
      }
      // Never nest a try: no real input has a try inside another try's range.
      // A try inside a handler is not nesting, and Java code has it, but the
      // generator does not emit one either: `m_try_depth` counts handlers too.
      // Dex `try_item`s are sorted and non-overlapping, so a nested
      // source-level try/catch reaches dex as disjoint ranges whose handler
      // lists overlap instead. The nested form also gives IR whose blocks
      // violate the contiguity precondition documented on
      // `ControlFlowGraph::add_catch_edges`. It aborts there whenever the inner
      // `.try_start` happens to begin a block, which depends on where the
      // may-throw instructions fall rather than on anything the splitter does.
      // Properties asserted on an impossible shape say nothing anyway.
      if (f.tries && m_try_depth == 0) {
        allowed.push_back(4);
      }
    }
    switch (allowed[m_rng.below((uint32_t)allowed.size())]) {
    case 1:
      return gen_if(depth);
    case 2:
      return gen_loop(depth);
    case 3:
      return gen_switch(depth);
    case 4:
      return gen_try(depth);
    default:
      return gen_straight();
    }
  }

  // A run of writes to uniquely named static fields. Unique names make the
  // no-code-lost check exact: if two writes stored to one field, losing one of
  // them would still leave that field's name present.
  std::string gen_straight() {
    uint32_t n = m_spec.run_code_units / (uint32_t)kSputCodeUnits;
    if (n == 0) {
      n = 1;
    }
    // Only about half the runs construct an object, so shapes occur both with
    // and without construction, and a property that fails only with it points
    // at construction.
    bool constructs = m_spec.features.object_construction && m_rng.percent(50);
    size_t defs = 0;
    auto gen_writes = [&](uint32_t count) {
      for (uint32_t i = 0; i < count; ++i) {
        if (!m_spec.features.value_pools) {
          std::string name = "rnd_m" + std::to_string(m_markers.size());
          m_markers.push_back(name);
          insn("(sput " + std::string(kValueReg) + " \"LFoo;." + name +
               ":I\")");
          continue;
        }
        // Interleave writes with redefinitions, so a run reads values defined
        // before it, in another block and possibly another region, and also
        // defines values read after it.
        if (m_rng.percent(25)) {
          gen_redef(kPoolRegs[m_rng.below(kPoolRegCount)]);
          defs++;
        }
        gen_pool_write(kPoolRegs[m_rng.below(kPoolRegCount)]);
      }
    };
    std::string shape = "straight";
    if (!constructs) {
      gen_writes(n);
    } else if (!m_spec.features.superclass_init || m_super_rng.percent(50)) {
      gen_contained_construction();
      gen_writes(n);
      shape = "straight+new";
    } else if (m_super_rng.percent(50)) {
      gen_superclass_construction();
      gen_writes(n);
      shape = "straight+subnew";
    } else {
      gen_superclass_construction_across_branch(n, gen_writes);
      shape = "straight+subnew/branch";
    }
    if (!m_spec.features.value_pools) {
      return shape;
    }
    return shape + "/d" + std::to_string(defs);
  }

  // --- value pools ----------------------------------------------------------

  static std::string reg(const PoolReg& pr) {
    return "v" + std::to_string(pr.reg);
  }

  // A pool register's entry-block definition.
  void gen_initial_def(const PoolReg& pr) {
    switch (pr.pool) {
    case Pool::Int:
      insn("(const " + reg(pr) + " " + std::to_string(pr.reg) + ")");
      break;
    case Pool::Boolean:
      insn("(const " + reg(pr) + " 1)");
      break;
    case Pool::Char:
      insn("(const " + reg(pr) + " 65)");
      break;
    case Pool::Object:
      insn("(const-string \"init" + std::to_string(pr.reg) + "\")");
      insn("(move-result-pseudo-object " + reg(pr) + ")");
      break;
    case Pool::Wide:
      insn("(const-wide " + reg(pr) + " " + std::to_string(pr.reg) + ")");
      break;
    }
  }

  // A later definition of a pool register, of the register's own type. The
  // `move-result` forms take it from an external call; the verifier types the
  // register by that call's return type.
  void gen_redef(const PoolReg& pr) {
    const auto lit = std::to_string(m_next_literal++ % 100);
    const bool from_call = m_rng.percent(35);
    switch (pr.pool) {
    case Pool::Int:
      if (from_call) {
        insn("(invoke-static (" + reg(pr) + ") \"LExt;.i:(I)I\")");
        insn("(move-result " + reg(pr) + ")");
      } else if (m_rng.percent(50)) {
        insn("(const " + reg(pr) + " " + lit + ")");
      } else {
        // Reads another int of the pool, so the def has a use of its own.
        const auto& other = kPoolRegs[m_rng.below(3)];
        insn("(add-int " + reg(pr) + " " + reg(pr) + " " + reg(other) + ")");
      }
      break;
    case Pool::Boolean:
      if (from_call) {
        insn("(invoke-static (" + reg(pr) + ") \"LExt;.z:(Z)Z\")");
        insn("(move-result " + reg(pr) + ")");
      } else {
        insn("(const " + reg(pr) + " " + (m_rng.percent(50) ? "1" : "0") + ")");
      }
      break;
    case Pool::Char:
      if (from_call) {
        insn("(invoke-static (" + reg(pr) + ") \"LExt;.c:(C)C\")");
        insn("(move-result " + reg(pr) + ")");
      } else {
        insn("(const " + reg(pr) + " " + std::to_string(66 + m_rng.below(26)) +
             ")");
      }
      break;
    case Pool::Object:
      if (from_call) {
        insn("(invoke-static (" + reg(pr) +
             ") \"LExt;.o:(Ljava/lang/Object;)Ljava/lang/Object;\")");
        insn("(move-result-object " + reg(pr) + ")");
      } else if (m_rng.percent(50)) {
        insn("(const-string \"s" + lit + "\")");
        insn("(move-result-pseudo-object " + reg(pr) + ")");
      } else if (m_rng.percent(70)) {
        // Constructed in the scratch register and moved into the pool register
        // once initialized, as compilers do for `o = new Object()`. Inside a
        // `try`, the `<init>` may throw to a handler that reads the pool
        // register, which must still hold its earlier object there.
        insn("(new-instance \"Ljava/lang/Object;\")");
        insn("(move-result-pseudo-object " + std::string(kObjReg) + ")");
        insn("(invoke-direct (" + std::string(kObjReg) +
             ") \"Ljava/lang/Object;.<init>:()V\")");
        insn("(move-object " + reg(pr) + " " + std::string(kObjReg) + ")");
      } else {
        insn("(const " + reg(pr) + " 0)");
      }
      break;
    case Pool::Wide:
      if (from_call) {
        insn("(invoke-static (" + reg(pr) + ") \"LExt;.j:(J)J\")");
        insn("(move-result-wide " + reg(pr) + ")");
      } else {
        insn("(const-wide " + reg(pr) + " " + lit + ")");
      }
      break;
    }
  }

  // A marker write that stores the register's current value.
  void gen_pool_write(const PoolReg& pr) {
    std::string name = "rnd_m" + std::to_string(m_markers.size());
    m_markers.push_back(name);
    std::string op;
    std::string type;
    switch (pr.pool) {
    case Pool::Int:
      op = "sput";
      type = "I";
      break;
    case Pool::Boolean:
      op = "sput-boolean";
      type = "Z";
      break;
    case Pool::Char:
      op = "sput-char";
      type = "C";
      break;
    case Pool::Object:
      op = "sput-object";
      type = "Ljava/lang/Object;";
      break;
    case Pool::Wide:
      op = "sput-wide";
      type = "J";
      break;
    }
    insn("(" + op + " " + reg(pr) + " \"LFoo;." + name + ":" + type + "\")");
  }

  // The `if` that opens a branch to `target`.
  std::string cond_branch(const std::string& target) {
    if (!m_spec.features.condition_pools) {
      return "(if-eqz " + std::string(kParamReg) + " :" + target + ")";
    }
    if (m_rng.percent(30)) {
      // Two ints of the pool (or the parameter).
      auto a = m_rng.percent(25) ? std::string(kParamReg)
                                 : reg(kPoolRegs[m_rng.below(3)]);
      auto b = reg(kPoolRegs[m_rng.below(3)]);
      static constexpr std::array<std::string_view, 4> kOps = {
          "if-eq", "if-ne", "if-lt", "if-ge"};
      return "(" + std::string(kOps[m_rng.below(4)]) + " " + a + " " + b +
             " :" + target + ")";
    }
    // Any narrow register: the parameter, an int, the boolean, the char, or an
    // object (a null test).
    std::string r = std::string(kParamReg);
    uint32_t pick = m_rng.below(7);
    if (pick < 5) {
      r = reg(kPoolRegs[pick]); // an int, the boolean or the char
    } else if (pick == 5) {
      r = reg(kPoolRegs[5 + m_rng.below(2)]); // an object
    }
    return std::string(m_rng.percent(50) ? "(if-eqz " : "(if-nez ") + r + " :" +
           target + ")";
  }

  std::string switch_selector() {
    if (!m_spec.features.condition_pools || m_rng.percent(40)) {
      return std::string(kParamReg);
    }
    // An int of the pool or the char.
    uint32_t pick = m_rng.below(4);
    return reg(kPoolRegs[pick < 3 ? pick : 4]);
  }

  // `new-instance T` plus its own exact-type `T.<init>`, adjacent. Outside a
  // `try` they share one block. Inside one, each instruction that may throw
  // ends its block, as in real code, so the pair spans several blocks there.
  void gen_contained_construction() {
    insn("(new-instance \"Ljava/lang/Object;\")");
    insn("(move-result-pseudo-object " + std::string(kObjReg) + ")");
    insn("(invoke-direct (" + std::string(kObjReg) +
         ") \"Ljava/lang/Object;.<init>:()V\")");
    gen_store_constructed(kObjReg);
  }

  // `new Sub()` after inlining a `Sub.<init>` that only calls `super()`: a
  // `new-instance` of the subclass and its superclass's `<init>`, adjacent.
  void gen_superclass_construction() {
    insn("(new-instance \"" + std::string(kSubClass) + "\")");
    insn("(move-result-pseudo-object " + std::string(kSubObjReg) + ")");
    insn("(invoke-direct (" + std::string(kSubObjReg) + ") \"" +
         std::string(kBaseClass) + ".<init>:()V\")");
    gen_store_constructed(kSubObjReg);
  }

  // `new Sub(p == 0 ? 1 : 2)` after inlining a `Sub.<init>(int x)` that only
  // calls `super(x)`, where each arm of the branch also runs part of the run's
  // writes. The object is uninitialized from the `new-instance` to the
  // `<init>` after the branch, in every block of both arms. The arms draw
  // their own hotness; the block of the `<init>` continues the run.
  template <typename GenWrites>
  void gen_superclass_construction_across_branch(uint32_t writes,
                                                 GenWrites& gen_writes) {
    insn("(new-instance \"" + std::string(kSubClass) + "\")");
    insn("(move-result-pseudo-object " + std::string(kSubObjReg) + ")");
    const bool run_hot = m_hot;
    auto els = fresh("subelse");
    auto join = fresh("subjoin");
    terminator("(if-eqz " + std::string(kParamReg) + " :" + els + ")");
    m_pending_hot = !m_super_rng.percent(m_spec.features.cold_percent);
    insn("(const " + std::string(kSuperArgReg) + " 1)");
    gen_writes(writes / 2);
    terminator("(goto :" + join + ")");
    label(els);
    m_pending_hot = !m_super_rng.percent(m_spec.features.cold_percent);
    insn("(const " + std::string(kSuperArgReg) + " 2)");
    gen_writes(writes - writes / 2);
    label(join);
    m_pending_hot = run_hot;
    insn("(invoke-direct (" + std::string(kSubObjReg) + " " +
         std::string(kSuperArgReg) + ") \"" + std::string(kBaseClass) +
         ".<init>:(I)V\")");
    gen_store_constructed(kSubObjReg);
  }

  // Stores the object just initialized in `reg` to a uniquely named static
  // field, which gives the construction a marker so the check that no code is
  // lost includes it. Without the store, a splitter that dropped the
  // construction as a unit would still leave every marker accounted for.
  void gen_store_constructed(std::string_view reg) {
    std::string name = "rnd_o" + std::to_string(m_markers.size());
    m_markers.push_back(name);
    insn("(sput-object " + std::string(reg) + " \"LFoo;." + name +
         ":Ljava/lang/Object;\")");
  }

  std::string gen_if(uint32_t depth) {
    auto els = fresh("else");
    auto join = fresh("join");
    terminator(cond_branch(els));
    auto then_shape = gen_body(depth - 1);
    terminator("(goto :" + join + ")");
    label(els);
    auto else_shape = gen_body(depth - 1);
    label(join);
    rejoin_filler();
    return "if(" + then_shape + "|" + else_shape + ")";
  }

  std::string gen_loop(uint32_t depth) {
    // One counter register per nesting level, so nested loops cannot clobber
    // each other's counters.
    std::string counter = "v" + std::to_string(kFirstLoopReg + m_loop_depth);
    auto head = fresh("head");
    auto exit_l = fresh("exit");
    // The counter is defined immediately before the loop, on every path that
    // reaches the head.
    insn("(const " + counter + " 3)");
    label(head);
    terminator("(if-eqz " + counter + " :" + exit_l + ")");
    m_loop_depth++;
    auto body_shape = gen_body(depth - 1);
    m_loop_depth--;
    insn("(sub-int " + counter + " " + counter + " " + std::string(kOneReg) +
         ")");
    terminator("(goto :" + head + ")");
    label(exit_l);
    rejoin_filler();
    return "loop(" + body_shape + ")";
  }

  std::string gen_switch(uint32_t depth) {
    uint32_t n_cases = 2 + m_rng.below(2);
    std::vector<std::string> cases;
    cases.reserve(n_cases);
    for (uint32_t i = 0; i < n_cases; ++i) {
      cases.push_back(fresh("case"));
    }
    auto join = fresh("join");
    std::ostringstream sw;
    sw << "(switch " << switch_selector() << " (";
    for (uint32_t i = 0; i < n_cases; ++i) {
      sw << ((i != 0u) ? " :" : ":") << cases[i];
    }
    sw << "))";
    terminator(sw.str());
    // Fallthrough after a switch is the default case.
    auto shape = "switch(" + gen_body(depth - 1);
    terminator("(goto :" + join + ")");
    for (uint32_t i = 0; i < n_cases; ++i) {
      case_label(cases[i], i);
      shape += "|" + gen_body(depth - 1);
      terminator("(goto :" + join + ")");
    }
    label(join);
    rejoin_filler();
    return shape + ")";
  }

  std::string gen_try(uint32_t depth) {
    auto tag = fresh("t");
    auto join = fresh("join");
    directive("(.try_start " + tag + ")");
    m_try_depth++;
    m_in_try_range = true;
    auto body_shape = gen_body(depth - 1);
    m_in_try_range = false;
    m_try_depth--;
    directive("(.try_end " + tag + ")");
    terminator("(goto :" + join + ")");
    directive("(.catch (" + tag + "))");
    // The handler starts with `move-exception`, as a real one does. Emitting
    // it inline is sound only because the generator never nests a try: with no
    // enclosing try range, the handler is covered by no try.
    insn("(move-exception " + std::string(kExcReg) + ")");
    m_try_depth++;
    auto handler_shape = gen_body(depth - 1);
    m_try_depth--;
    terminator("(goto :" + join + ")");
    label(join);
    rejoin_filler();
    return "try(" + body_shape + "->catch(" + handler_shape + "))";
  }

  const RandomCfgSpec& m_spec;
  Rng m_rng;
  // The draws of `superclass_init` alone, so that turning it on leaves every
  // other draw, and with them the rest of the method, as they were.
  Rng m_super_rng;
  std::ostringstream m_oss;
  std::vector<std::string> m_markers;
  std::string m_shape;
  bool m_pending_block{true};
  // Whether the pending block continues the straight run before it.
  bool m_continues_run{false};
  // The hotness of the block being emitted.
  bool m_hot{true};
  // When set, the hotness of the pending block, in place of the usual rule.
  std::optional<bool> m_pending_hot;
  // Whether the code being emitted lies in a try range (not a handler).
  bool m_in_try_range{false};
  uint32_t m_next_label{0};
  uint32_t m_next_src_block{0};
  uint32_t m_try_depth{0};
  uint32_t m_loop_depth{0};
  uint32_t m_next_literal{0};
};

} // namespace

RandomCfg generateRandomCfg(const RandomCfgSpec& spec) {
  return Generator(spec).run();
}

std::vector<DexClass*> randomCfgClasses() {
  auto get = [](std::string_view name, const DexType* super) {
    auto* cls = type_class(DexType::make_type(std::string(name)));
    return cls != nullptr ? cls : defineInStoreClass(name, super);
  };
  auto* base = get(kBaseClass, type::java_lang_Object());
  return {base, get(kSubClass, base->get_type())};
}

} // namespace method_splitting_test
