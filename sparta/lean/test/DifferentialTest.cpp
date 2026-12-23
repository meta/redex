/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Differential test of Sparta's Patricia trees against LeanSparta.
//
// Each test runs random operations on a pool of maps (or sets) in three
// worlds at once and compares them after every step:
//   - Sparta's PatriciaTreeMap or PatriciaTreeSet;
//   - LeanSparta's Map or Set, through the C interface of
//     test/LeanSpartaExport.lean; their operations are proven in Lean;
//   - a std::map or std::set model of what each operation means.
// Patricia trees are canonical: two correct trees with the same contents
// have the same shape. So after every step, Sparta's tree and Lean's tree
// must both equal the tree that Lean's proven insertion builds from the
// model's contents, and Sparta's tree must keep its shape invariant.
//
// Some combining functions depend on the order of their arguments, and some
// return the default value for two other values, so that a wrong argument
// order or a branch left with an empty child shows. Every function meets the
// conditions that PatriciaTreeMap.h states for the operation it is passed
// to, because Sparta's result depends on the tree shape when one fails.
//
// Random choices take the generator's output `%` a bound rather than going
// through std::uniform_int_distribution, whose results differ between
// standard libraries, so that a seed runs the same operations everywhere.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <map>
#include <optional>
#include <random>
#include <ranges>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <type_traits>
#include <vector>

#include <gtest/gtest.h>
#include <lean/lean.h>

#include <sparta/PatriciaTreeMap.h>
#include <sparta/PatriciaTreeSet.h>

namespace {

// The C interface of test/LeanSpartaExport.lean, for keys of width W bits.
// Every function takes ownership of its lean_object arguments. A map
// function takes the map's default value first.
#define LEANSPARTA_DECLARE(W, Key)                                            \
  lean_object* lsp##W##_empty(uint32_t);                                      \
  lean_object* lsp##W##_insert(uint32_t, lean_object*, Key, uint32_t);        \
  lean_object* lsp##W##_remove(uint32_t, lean_object*, Key);                  \
  lean_object* lsp##W##_update(uint32_t, uint8_t, lean_object*, Key);         \
  lean_object* lsp##W##_union(uint32_t, uint8_t, lean_object*, lean_object*); \
  lean_object* lsp##W##_inter(uint32_t, uint8_t, lean_object*, lean_object*); \
  lean_object* lsp##W##_diff(uint32_t, uint8_t, lean_object*, lean_object*);  \
  uint32_t lsp##W##_at(uint32_t, lean_object*, Key);                          \
  uint8_t lsp##W##_leq(uint32_t, uint8_t, lean_object*, lean_object*);        \
  uint8_t lsp##W##_equal(uint32_t, lean_object*, lean_object*);               \
  lean_object* lsp##W##_transform(uint32_t, uint8_t, lean_object*);           \
  lean_object* lsp##W##_filter(uint32_t, uint8_t, lean_object*);              \
  lean_object* lsp##W##_erase_matching(uint32_t, lean_object*, Key);          \
  lean_object* lsp##W##_ref_insert(uint32_t, lean_object*, Key, uint32_t);    \
  lean_object* lsp##W##_shape(uint32_t, lean_object*);                        \
  lean_object* lsp##W##_set_empty(uint8_t);                                   \
  lean_object* lsp##W##_set_insert(lean_object*, Key);                        \
  lean_object* lsp##W##_set_remove(lean_object*, Key);                        \
  lean_object* lsp##W##_set_union(lean_object*, lean_object*);                \
  lean_object* lsp##W##_set_inter(lean_object*, lean_object*);                \
  lean_object* lsp##W##_set_diff(lean_object*, lean_object*);                 \
  uint8_t lsp##W##_set_subset(lean_object*, lean_object*);                    \
  uint8_t lsp##W##_set_equal(lean_object*, lean_object*);                     \
  lean_object* lsp##W##_set_erase_matching(lean_object*, Key);                \
  lean_object* lsp##W##_set_ref_insert(lean_object*, Key);                    \
  lean_object* lsp##W##_set_filter(uint8_t, lean_object*);                    \
  uint8_t lsp##W##_set_contains(lean_object*, Key);                           \
  lean_object* lsp##W##_set_shape(lean_object*);

extern "C" {
void lean_initialize_runtime_module();
lean_object* initialize_LeanSpartaExport(uint8_t builtin);
LEANSPARTA_DECLARE(32, uint32_t)
LEANSPARTA_DECLARE(64, uint64_t)
}

#define LEANSPARTA_BIND(W)                                                \
  static constexpr auto empty = lsp##W##_empty;                           \
  static constexpr auto insert = lsp##W##_insert;                         \
  static constexpr auto remove = lsp##W##_remove;                         \
  static constexpr auto update = lsp##W##_update;                         \
  static constexpr auto unite = lsp##W##_union;                           \
  static constexpr auto inter = lsp##W##_inter;                           \
  static constexpr auto diff = lsp##W##_diff;                             \
  static constexpr auto at = lsp##W##_at;                                 \
  static constexpr auto leq = lsp##W##_leq;                               \
  static constexpr auto equal = lsp##W##_equal;                           \
  static constexpr auto transform = lsp##W##_transform;                   \
  static constexpr auto filter = lsp##W##_filter;                         \
  static constexpr auto erase_matching = lsp##W##_erase_matching;         \
  static constexpr auto ref_insert = lsp##W##_ref_insert;                 \
  static constexpr auto shape = lsp##W##_shape;                           \
  static constexpr auto set_empty = lsp##W##_set_empty;                   \
  static constexpr auto set_insert = lsp##W##_set_insert;                 \
  static constexpr auto set_remove = lsp##W##_set_remove;                 \
  static constexpr auto set_union = lsp##W##_set_union;                   \
  static constexpr auto set_inter = lsp##W##_set_inter;                   \
  static constexpr auto set_diff = lsp##W##_set_diff;                     \
  static constexpr auto set_subset = lsp##W##_set_subset;                 \
  static constexpr auto set_equal = lsp##W##_set_equal;                   \
  static constexpr auto set_erase_matching = lsp##W##_set_erase_matching; \
  static constexpr auto set_ref_insert = lsp##W##_set_ref_insert;         \
  static constexpr auto set_filter = lsp##W##_set_filter;                 \
  static constexpr auto set_contains = lsp##W##_set_contains;             \
  static constexpr auto set_shape = lsp##W##_set_shape;

template <typename Key>
struct Lean;

template <>
struct Lean<uint32_t> {
  LEANSPARTA_BIND(32)
};

template <>
struct Lean<uint64_t> {
  LEANSPARTA_BIND(64)
};

// For a Lean function that consumes an argument the caller keeps.
lean_object* shared(lean_object* o) {
  lean_inc(o);
  return o;
}

// Stores `value` in `slot`, releasing the old tree. `value` may be the old
// tree itself, so it must hold its own reference before the release.
void replace(lean_object*& slot, lean_object* value) {
  lean_dec(slot);
  slot = value;
}

// A Bool that the C interface returns as 1 or 0.
bool lean_bool(uint8_t b) {
  if (b > 1) {
    std::abort();
  }
  return b == 1;
}

void initialize_lean_once() {
  static const bool initialized = [] {
    lean_initialize_runtime_module();
    // A combining-function id the interface does not accept panics; exit
    // then, instead of going on with the default value `panic!` returns.
    lean_set_exit_on_panic(true);
    lean_object* result = initialize_LeanSpartaExport(/* builtin */ 1);
    if (!lean_io_result_is_ok(result)) {
      lean_io_result_show_error(result);
      std::abort();
    }
    lean_dec_ref(result);
    lean_io_mark_end_initialization();
    return true;
  }();
  (void)initialized;
}

constexpr uint32_t kAllOnes = 0xFFFFFFFF;

// The combining functions, update functions and filter predicates of
// test/LeanSpartaExport.lean (`combine`, `updateFn`, `keepFn`), with the
// same names and ids. An unknown id aborts, as it panics there.

// `r` when `l` is the default `d`, `l` when `r` is, else `both`: a combining
// function with `d` as its identity on both sides.
uint32_t unless_default(uint32_t d, uint32_t l, uint32_t r, uint32_t both) {
  return l == d ? r : r == d ? l : both;
}

// The left value unless it is `d`: depends on the order of its arguments.
uint32_t left_unless(uint32_t d, uint32_t l, uint32_t r) {
  return l != d ? l : r;
}

// The value both agree on, else `d`: returns the default for two other
// values.
uint32_t agree(uint32_t d, uint32_t l, uint32_t r) {
  return unless_default(d, l, r, l == r ? l : d);
}

// The left value if it is not larger, else `d`: both of the above.
uint32_t left_if_le(uint32_t d, uint32_t l, uint32_t r) {
  return unless_default(d, l, r, l <= r ? l : d);
}

// The bits of `l` that `r` does not set.
uint32_t and_not(uint32_t l, uint32_t r) { return l & ~r; }

// The left value if it is larger, else 0.
uint32_t left_if_gt(uint32_t l, uint32_t r) { return l > r ? l : 0; }

// The bits of `l` and the bits `r` does not set.
uint32_t or_not(uint32_t l, uint32_t r) { return l | ~r; }

uint32_t combine(uint8_t fid, uint32_t l, uint32_t r) {
  switch (fid) {
  case 0:
    return left_unless(0, l, r);
  case 1:
    return agree(0, l, r);
  case 2:
    return left_if_le(0, l, r);
  case 3:
    return l | r;
  case 4:
    return l & r;
  case 5:
    return and_not(l, r);
  case 6:
    return left_if_gt(l, r);
  case 7:
    return or_not(l, r);
  case 8:
    return left_unless(kAllOnes, l, r);
  case 9:
    return agree(kAllOnes, l, r);
  case 10:
    return left_if_le(kAllOnes, l, r);
  default:
    std::abort();
  }
}

uint32_t update_value(uint8_t gid, uint32_t v) {
  switch (gid) {
  case 0:
    return v + 1;
  case 1:
    return 0;
  case 2:
    return v * 2;
  case 3:
    return v ^ 1;
  default:
    std::abort();
  }
}

// Sets pass the value 0, so predicate 1 keeps every element there: the
// filter that changes nothing.
bool keep_binding(uint8_t pid, uint64_t k, uint32_t v) {
  switch (pid) {
  case 0:
    return k % 2 == 1;
  case 1:
    return v % 2 == 0;
  case 2:
    return (static_cast<uint32_t>(k) ^ v) % 3 != 0;
  default:
    std::abort();
  }
}

// The combining functions each operation may get. With the default d, union
// needs f(x, x) == x and d as identity on both sides; intersection needs
// f(x, x) == x; difference needs f(x, x) == d and f(d, x) == d.
// Intersection's condition does not involve d, so 8-10 would meet it with
// the bottom default too. They are left out there because those maps hold
// only the values 0-4 (`random_value`), so the cases of 8-10 for all ones
// would never fire.
struct FunctionChoice {
  std::vector<uint8_t> union_ids, intersection_ids, difference_ids;
};

FunctionChoice functions_for_default(uint32_t d) {
  if (d == 0) {
    return {{0, 1, 2, 3}, {0, 1, 2, 3, 4}, {5, 6}};
  }
  return {{4, 8, 9, 10}, {0, 1, 2, 3, 4, 8, 9, 10}, {7}};
}

// Keys mix small numbers, numbers built from a few bit positions, random
// values and the boundary keys 0, all ones and the top bit alone, so that
// tree shapes vary from flat to deep.
template <typename Key>
class KeyGenerator {
  static constexpr int kBits = std::numeric_limits<Key>::digits;

 public:
  explicit KeyGenerator(std::mt19937_64& rng) : m_rng(rng) {
    for (int i = 0; i < 24; ++i) {
      m_random_keys.push_back(static_cast<Key>(m_rng()));
    }
    constexpr Key kTopBit = Key{1} << (kBits - 1);
    m_random_keys.insert(m_random_keys.end(),
                         {Key{0}, std::numeric_limits<Key>::max(), kTopBit});
  }

  Key next() {
    static constexpr std::array bits{0, 1, 2, 3, 5, 9, 17, 31, 32, 40, 63};
    switch (m_rng() % 3) {
    case 0:
      return static_cast<Key>(m_rng() % 16);
    case 1: {
      Key k = 0;
      for (int b : bits) {
        if (b < kBits && m_rng() % 2) {
          k |= Key{1} << b;
        }
      }
      return k;
    }
    default:
      return m_random_keys[m_rng() % m_random_keys.size()];
    }
  }

 private:
  std::mt19937_64& m_rng;
  std::vector<Key> m_random_keys;
};

// Keys and values of a tree, with keys widened to 64 bits; a set's elements
// have the value 0.
using Bindings = std::vector<std::pair<uint64_t, uint32_t>>;

// A tree written out in preorder, in the format of `shape` in
// test/LeanSpartaExport.lean: tag 0 = empty, 1 = leaf (key, value),
// 2 = branch (prefix, bit, left, right); keys as 64 bits, little-endian.
class ShapeWriter {
 public:
  void empty() { m_bytes.push_back(0); }
  void leaf(uint64_t key, uint32_t value) {
    m_bytes.push_back(1);
    put64(key);
    put32(value);
  }
  void branch(uint64_t prefix, uint64_t bit) {
    m_bytes.push_back(2);
    put64(prefix);
    put64(bit);
  }
  const std::string& bytes() const { return m_bytes; }

 private:
  void put32(uint32_t x) {
    for (int i = 0; i < 4; ++i) {
      m_bytes.push_back(static_cast<char>((x >> (8 * i)) & 0xff));
    }
  }
  void put64(uint64_t x) {
    put32(static_cast<uint32_t>(x));
    put32(static_cast<uint32_t>(x >> 32));
  }
  std::string m_bytes;
};

// Reads a tree written in the format of `ShapeWriter`.
class ShapeReader {
 public:
  explicit ShapeReader(std::string_view bytes) : m_rest(bytes) {}

  // Reads one tree and collects its leaves; false when the next bytes do not
  // hold a tree.
  bool tree() {
    if (m_rest.empty()) {
      return false;
    }
    const char tag = m_rest.front();
    m_rest.remove_prefix(1);
    switch (tag) {
    case 0:
      return true;
    case 1: {
      const auto key = number(8);
      const auto value = number(4);
      if (!key || !value) {
        return false;
      }
      m_leaves.emplace_back(*key, static_cast<uint32_t>(*value));
      return true;
    }
    case 2:
      return number(8) && number(8) && tree() && tree();
    default:
      return false;
    }
  }

  bool done() const { return m_rest.empty(); }
  Bindings& leaves() { return m_leaves; }

 private:
  // A little-endian number of `width` bytes.
  std::optional<uint64_t> number(size_t width) {
    if (m_rest.size() < width) {
      return std::nullopt;
    }
    uint64_t x = 0;
    for (size_t i = 0; i < width; ++i) {
      x |= uint64_t{static_cast<uint8_t>(m_rest[i])} << (8 * i);
    }
    m_rest.remove_prefix(width);
    return x;
  }

  std::string_view m_rest;
  Bindings m_leaves;
};

// The leaves of a tree written in the format of `ShapeWriter`, in preorder,
// or nullopt when the bytes do not hold exactly one tree.
std::optional<Bindings> read_leaves(std::string_view shape) {
  ShapeReader reader(shape);
  if (reader.tree() && reader.done()) {
    return std::move(reader.leaves());
  }
  return std::nullopt;
}

std::string lean_shape(lean_object* bytes) {
  std::string out(reinterpret_cast<const char*>(lean_sarray_cptr(bytes)),
                  lean_sarray_size(bytes));
  lean_dec(bytes);
  return out;
}

// What the test reads from Sparta's tree, without relying on its shape
// invariant.
struct Inspected {
  // The tree in the format of `ShapeWriter`.
  std::string shape;
  // The leaves, in the order the shape lists them.
  Bindings leaves;
  // The first break of the shape invariant, if any.
  std::optional<std::string> broken;
};

// Reads Sparta's tree through the container's single root pointer.
template <typename Key, typename Value>
class SpartaTree {
  using Node = sparta::pt_core::PatriciaTreeNode<Key, Value>;
  using Root = boost::intrusive_ptr<Node>;

 public:
  // `value_of` gives a leaf's value for the shape; `is_default` tells a
  // stored default value apart.
  template <typename Container, typename ValueOf, typename IsDefault>
  static Inspected inspect(const Container& c,
                           ValueOf value_of,
                           IsDefault is_default) {
    Inspector<ValueOf, IsDefault> inspector{value_of, is_default};
    if (const Node* root = root_of(c)) {
      inspector.tree(*root);
    } else {
      inspector.shape.empty();
    }
    inspector.out.shape = inspector.shape.bytes();
    return std::move(inspector.out);
  }

 private:
  // The container's only member is `m_core`, whose only member is its root
  // `m_tree`, a boost::intrusive_ptr that holds nothing but the node pointer.
  // The asserts check the sizes and that the first member shares the
  // container's address; that this member is the root was checked by reading
  // PatriciaTreeMap.h, PatriciaTreeSet.h and PatriciaTreeCore.h. Only the
  // pointer is copied, so no intrusive_ptr is made from the container's
  // bytes.
  template <typename Container>
  static const Node* root_of(const Container& c) {
    static_assert(sizeof(Container) == sizeof(Root) &&
                      sizeof(Root) == sizeof(const Node*),
                  "the container holds nothing but its root pointer");
    static_assert(std::is_standard_layout_v<Container> &&
                      std::is_standard_layout_v<Root>,
                  "the container and its root pointer share an address");
    const Node* root = nullptr;
    std::memcpy(&root, &c, sizeof(root));
    return root;
  }

  template <typename ValueOf, typename IsDefault>
  struct Inspector {
    ValueOf value_of;
    IsDefault is_default;
    ShapeWriter shape;
    Inspected out;

    void note(const char* what) {
      if (!out.broken) {
        out.broken = what;
      }
    }

    void tree(const Node& n) {
      if (const auto* leaf = n.as_leaf()) {
        const uint32_t value = value_of(*leaf);
        shape.leaf(leaf->key(), value);
        out.leaves.emplace_back(leaf->key(), value);
        if (is_default(*leaf)) {
          note("default value stored");
        }
        return;
      }
      const auto* b = n.as_branch();
      const Key p = b->prefix(), m = b->branching_bit();
      shape.branch(p, m);
      if (m == 0 || (m & (m - 1)) != 0 || (p & (m - 1)) != p) {
        note("branch header");
      }
      const Node* left = b->left_tree().get();
      const Node* right = b->right_tree().get();
      if (!keys_inside(left, p, m, false) || !keys_inside(right, p, m, true)) {
        note("key outside its branch");
      }
      child(left);
      child(right);
    }

    // A branch's child, which unlike the root must not be empty.
    void child(const Node* n) {
      if (n == nullptr) {
        shape.empty();
        note("branch with an empty child");
      } else {
        tree(*n);
      }
    }
  };

  // Whether every key under `n` agrees with the prefix `p` on the bits below
  // `m`, and has the bit `m` set exactly when `bit_set`.
  static bool keys_inside(const Node* n, Key p, Key m, bool bit_set) {
    if (n == nullptr) {
      return true;
    }
    if (const auto* leaf = n->as_leaf()) {
      const Key k = leaf->key();
      return (k & (m - 1)) == p && ((k & m) != 0) == bit_set;
    }
    const auto* b = n->as_branch();
    return keys_inside(b->left_tree().get(), p, m, bit_set) &&
           keys_inside(b->right_tree().get(), p, m, bit_set);
  }
};

// Counts each kind of disagreement and keeps the first report of each.
class Findings {
 public:
  void add(const std::string& kind, const std::string& detail) {
    Entry& entry = m_entries[kind];
    if (entry.count++ == 0) {
      entry.first = detail;
    }
  }
  // Each kind, with its count and its first report; empty when all agree.
  std::string report() const {
    std::ostringstream out;
    for (const auto& [kind, entry] : m_entries) {
      out << kind << ": " << entry.count << " times; first: " << entry.first
          << "\n";
    }
    return out.str();
  }

 private:
  struct Entry {
    long count = 0;
    std::string first;
  };
  std::map<std::string, Entry> m_entries;
};

// Where a finding happened: the step and what was done or checked.
std::string at_step(long step, std::string_view what) {
  return "step " + std::to_string(step) + ": " + std::string(what);
}

template <typename Key>
std::string text(const std::map<Key, uint32_t>& m) {
  std::ostringstream out;
  const char* separator = "";
  out << "{";
  for (const auto& [k, v] : m) {
    out << separator << k << " -> " << v;
    separator = ", ";
  }
  out << "}";
  return out.str();
}

template <typename Key>
std::string text(const std::set<Key>& s) {
  std::ostringstream out;
  const char* separator = "";
  out << "{";
  for (Key k : s) {
    out << separator << k;
    separator = ", ";
  }
  out << "}";
  return out.str();
}

// The contents of a tree in key order, without values when `values` is
// false; nullopt stands for bytes that hold no tree.
std::string text(const std::optional<Bindings>& leaves, bool values) {
  if (!leaves) {
    return "unreadable bytes";
  }
  if (!values) {
    const auto keys = std::views::keys(*leaves);
    return text(std::set<uint64_t>(keys.begin(), keys.end()));
  }
  return text(std::map<uint64_t, uint32_t>(leaves->begin(), leaves->end()));
}

// Sparta's "did anything change?" against the model's.
void expect_changed(bool actual,
                    bool expected,
                    const std::string& at,
                    Findings& findings) {
  if (actual != expected) {
    findings.add("Sparta: change flag",
                 at + "; expected " + (expected ? "true" : "false"));
  }
}

// Sparta's bindings in iteration order against the leaves of its tree in
// preorder, and its size and emptiness against the model's. Only for a tree
// that keeps the shape invariant: iterating a branch with an empty child is
// undefined.
void check_iteration(const Bindings& iterated,
                     const Bindings& leaves,
                     size_t size,
                     bool empty,
                     size_t model_size,
                     const std::string& at,
                     Findings& findings) {
  if (iterated != leaves) {
    findings.add("Sparta: iteration order", at);
  }
  if (size != model_size || empty != (model_size == 0)) {
    findings.add("Sparta: size or empty", at);
  }
}

// One tree of the pool after a step, in Sparta and in Lean, and the
// canonical tree for the model's contents.
struct TreeComparison {
  const Inspected& cpp;
  // Lean's tree and the canonical tree, in the format of `ShapeWriter`.
  std::string_view lean, canonical;
  // The step, its operation and the tree checked.
  std::string at;
  // False for sets, whose shapes carry no values.
  bool values;
};

// Records a broken or wrong Sparta tree and a wrong Lean tree; true when
// either is wrong, so that the caller rebuilds that tree from its model.
bool record(const TreeComparison& c, Findings& findings) {
  const auto report = [&](const std::optional<Bindings>& got) {
    return c.at + "; expected " + text(read_leaves(c.canonical), c.values) +
           ", got " + text(got, c.values);
  };
  const bool cpp_wrong = c.cpp.broken || c.cpp.shape != c.canonical;
  if (c.cpp.broken) {
    findings.add("Sparta: " + *c.cpp.broken, report(c.cpp.leaves));
  } else if (cpp_wrong) {
    findings.add("Sparta: wrong tree", report(c.cpp.leaves));
  }
  const bool lean_wrong = c.lean != c.canonical;
  if (lean_wrong) {
    findings.add("Lean: wrong tree", report(read_leaves(c.lean)));
  }
  return cpp_wrong || lean_wrong;
}

/*
 * Maps.
 */

template <uint32_t Default, sparta::AbstractValueKind Kind>
struct U32Value final
    : public sparta::AbstractMapValue<U32Value<Default, Kind>> {
  using type = uint32_t;
  static type default_value() { return Default; }
  static bool is_default_value(const type& x) { return x == Default; }
  static bool equals(const type& a, const type& b) { return a == b; }
  // The subset order on bit sets: 0 is the bottom, all ones the top.
  static bool leq(const type& a, const type& b) { return (a & ~b) == 0; }
  constexpr static sparta::AbstractValueKind default_value_kind = Kind;
};

template <typename Key, uint32_t Default>
class MapTest {
  static_assert(Default == 0 || Default == kAllOnes,
                "the default is the bottom or the top of the bit sets");
  static constexpr bool kTop = Default != 0;
  using Value = U32Value<Default,
                         kTop ? sparta::AbstractValueKind::Top
                              : sparta::AbstractValueKind::Bottom>;
  using Map = sparta::PatriciaTreeMap<Key, uint32_t, Value>;
  using Model = std::map<Key, uint32_t>;
  using L = Lean<Key>;
  static constexpr int kSlots = 6;

 public:
  explicit MapTest(uint64_t seed)
      : m_rng(seed),
        m_keys(m_rng),
        m_functions(functions_for_default(Default)) {
    initialize_lean_once();
    for (auto& t : m_lean) {
      t = L::empty(Default);
    }
  }

  ~MapTest() {
    for (auto& t : m_lean) {
      lean_dec(t);
    }
  }

  void run(long steps, Findings& findings) {
    for (m_step = 1; m_step <= steps; ++m_step) {
      step(findings);
    }
  }

 private:
  enum class Op {
    Insert,
    Remove,
    Update,
    Union,
    Intersection,
    Difference,
    Transform,
    Filter,
    EraseMatching,
    Assign,
    Compare,
    Clear
  };

  // Each operation is drawn as often as it appears here.
  static constexpr std::array kOps{
      Op::Insert,        Op::Insert,     Op::Insert,    Op::Insert,
      Op::Remove,        Op::Update,     Op::Union,     Op::Union,
      Op::Intersection,  Op::Difference, Op::Transform, Op::Filter,
      Op::EraseMatching, Op::Assign,     Op::Compare,   Op::Clear,
  };

  static uint32_t model_at(const Model& m, Key k) {
    auto it = m.find(k);
    return it == m.end() ? Default : it->second;
  }

  static void model_set(Model& m, Key k, uint32_t v) {
    if (v == Default) {
      m.erase(k);
    } else {
      m[k] = v;
    }
  }

  uint32_t random_value() {
    if (kTop) {
      static constexpr std::array<uint32_t, 7> values{
          kAllOnes, 0, 1, 2, 3, 6, kAllOnes - 1};
      return values[m_rng() % values.size()];
    }
    return static_cast<uint32_t>(m_rng() % 5);
  }

  uint8_t pick(const std::vector<uint8_t>& ids) {
    return ids[m_rng() % ids.size()];
  }

  void step(Findings& findings) {
    const int dst = static_cast<int>(m_rng() % kSlots);
    const int src = static_cast<int>(m_rng() % kSlots);
    const Key k = m_keys.next();
    Map& cpp = m_cpp[dst];
    lean_object*& lean = m_lean[dst];
    Model& model = m_model[dst];
    std::ostringstream op;
    switch (kOps[m_rng() % kOps.size()]) {
    case Op::Insert: {
      const uint32_t v = random_value();
      op << "m" << dst << ".insert_or_assign(" << k << ", " << v << ")";
      cpp.insert_or_assign(k, v);
      lean = L::insert(Default, lean, k, v);
      model_set(model, k, v);
      break;
    }
    case Op::Remove:
      op << "m" << dst << ".remove(" << k << ")";
      cpp.remove(k);
      lean = L::remove(Default, lean, k);
      model.erase(k);
      break;
    case Op::Update: {
      const auto gid = static_cast<uint8_t>(m_rng() % 4);
      op << "m" << dst << ".update(g" << static_cast<int>(gid) << ", " << k
         << ")";
      cpp.update([gid](const uint32_t& v) { return update_value(gid, v); }, k);
      lean = L::update(Default, gid, lean, k);
      model_set(model, k, update_value(gid, model_at(model, k)));
      break;
    }
    case Op::Union:
      combine_maps(Combination::Union, dst, src, findings);
      return;
    case Op::Intersection:
      combine_maps(Combination::Intersection, dst, src, findings);
      return;
    case Op::Difference:
      combine_maps(Combination::Difference, dst, src, findings);
      return;
    case Op::Transform: {
      const auto gid = static_cast<uint8_t>(m_rng() % 4);
      op << "m" << dst << ".transform(g" << static_cast<int>(gid) << ")";
      const bool changed = cpp.transform(
          [gid](const uint32_t& v) { return update_value(gid, v); });
      lean = L::transform(Default, gid, lean);
      Model next;
      for (const auto& [key, v] : model) {
        model_set(next, key, update_value(gid, v));
      }
      expect_changed(changed, next != model, at_step(m_step, op.str()),
                     findings);
      model = next;
      break;
    }
    case Op::Filter: {
      const auto pid = static_cast<uint8_t>(m_rng() % 3);
      op << "m" << dst << ".filter(p" << static_cast<int>(pid) << ")";
      cpp.filter([pid](const Key& key, const uint32_t& v) {
        return keep_binding(pid, key, v);
      });
      lean = L::filter(Default, pid, lean);
      std::erase_if(model, [pid](const auto& kv) {
        return !keep_binding(pid, kv.first, kv.second);
      });
      break;
    }
    case Op::EraseMatching: {
      const Key mask = m_keys.next();
      op << "m" << dst << ".erase_all_matching(" << mask << ")";
      const bool changed = cpp.erase_all_matching(mask);
      lean = L::erase_matching(Default, lean, mask);
      const auto erased = std::erase_if(
          model, [mask](const auto& kv) { return (kv.first & mask) != 0; });
      expect_changed(changed, erased != 0, at_step(m_step, op.str()), findings);
      break;
    }
    case Op::Assign:
      op << "m" << dst << " = m" << src;
      cpp = m_cpp[src];
      replace(lean, shared(m_lean[src]));
      model = m_model[src];
      break;
    case Op::Compare:
      compare(dst, src, k, findings);
      return;
    case Op::Clear:
      op << "m" << dst << ".clear()";
      cpp.clear();
      lean_dec(lean);
      lean = L::empty(Default);
      model.clear();
      break;
    }
    check_all(op.str(), findings);
  }

  enum class Combination { Union, Intersection, Difference };

  // The keys of `s` and `t`.
  static std::set<Key> keys_of(const Model& s, const Model& t) {
    std::set<Key> keys;
    for (const auto& kv : s) {
      keys.insert(kv.first);
    }
    for (const auto& kv : t) {
      keys.insert(kv.first);
    }
    return keys;
  }

  // The model of union_with, intersection_with or difference_with.
  static Model combined(Combination c,
                        const Model& s,
                        const Model& t,
                        uint8_t fid) {
    Model out;
    for (Key k : keys_of(s, t)) {
      const bool in_s = s.contains(k), in_t = t.contains(k);
      const uint32_t a = model_at(s, k), b = model_at(t, k);
      if (in_s && in_t) {
        model_set(out, k, combine(fid, a, b));
      } else if (in_s && c != Combination::Intersection) {
        model_set(out, k, a);
      } else if (in_t && c == Combination::Union) {
        model_set(out, k, b);
      }
    }
    return out;
  }

  void combine_maps(Combination c, int dst, int src, Findings& findings) {
    const uint8_t fid = c == Combination::Union ? pick(m_functions.union_ids)
                        : c == Combination::Intersection
                            ? pick(m_functions.intersection_ids)
                            : pick(m_functions.difference_ids);
    auto f = [fid](const uint32_t& a, const uint32_t& b) {
      return combine(fid, a, b);
    };
    const char* name = c == Combination::Union          ? "union_with"
                       : c == Combination::Intersection ? "intersection_with"
                                                        : "difference_with";
    std::ostringstream op;
    op << "m" << dst << " = " << text(m_model[dst]) << "; m" << src << " = "
       << text(m_model[src]) << "; m" << dst << "." << name << "(f"
       << static_cast<int>(fid) << ", m" << src << ")";

    const Model expected = combined(c, m_model[dst], m_model[src], fid);
    lean_object* s = m_lean[dst];
    lean_object* t = shared(m_lean[src]);
    if (c == Combination::Union) {
      m_cpp[dst].union_with(f, m_cpp[src]);
      m_lean[dst] = L::unite(Default, fid, s, t);
    } else if (c == Combination::Intersection) {
      m_cpp[dst].intersection_with(f, m_cpp[src]);
      m_lean[dst] = L::inter(Default, fid, s, t);
    } else {
      m_cpp[dst].difference_with(f, m_cpp[src]);
      m_lean[dst] = L::diff(Default, fid, s, t);
    }
    m_model[dst] = expected;
    check_all(op.str(), findings);
  }

  // The canonical tree for the bindings of `model`, built by Lean's plain
  // insertion (`Tree.alter`, no shortcuts): every correct tree with these
  // bindings has this shape.
  static std::string canonical_shape(const Model& model) {
    lean_object* map = L::empty(Default);
    for (const auto& [k, v] : model) {
      map = L::ref_insert(Default, map, k, v);
    }
    return lean_shape(L::shape(Default, map));
  }

  // `at`, `leq` and `equals` against the model.
  void compare(int a, int b, Key k, Findings& findings) {
    const Model& ma = m_model[a];
    const Model& mb = m_model[b];
    const bool leq = std::ranges::all_of(keys_of(ma, mb), [&](Key key) {
      return Value::leq(model_at(ma, key), model_at(mb, key));
    });
    const bool equal = ma == mb;
    std::ostringstream what;
    what << "m" << a << " = " << text(ma) << ", m" << b << " = " << text(mb)
         << ", key " << k;
    const std::string at = at_step(m_step, what.str());
    auto expect = [&](bool ok, const char* kind) {
      if (!ok) {
        findings.add(kind, at);
      }
    };
    expect(m_cpp[a].at(k) == model_at(ma, k), "Sparta: at");
    expect(L::at(Default, shared(m_lean[a]), k) == model_at(ma, k), "Lean: at");
    expect(m_cpp[a].leq(m_cpp[b]) == leq, "Sparta: leq");
    expect(lean_bool(L::leq(Default, kTop, shared(m_lean[a]),
                            shared(m_lean[b]))) == leq,
           "Lean: leq");
    expect(m_cpp[a].equals(m_cpp[b]) == equal, "Sparta: equals");
    expect(lean_bool(L::equal(Default, shared(m_lean[a]), shared(m_lean[b]))) ==
               equal,
           "Lean: equals");
  }

  // After an operation: every tree, because an operation on one tree must
  // not change another tree that shares nodes with it.
  void check_all(const std::string& op, Findings& findings) {
    for (int i = 0; i < kSlots; ++i) {
      check(i, op, findings);
    }
  }

  // Tree `i` after the operation `op`: Sparta's and Lean's trees against the
  // canonical tree for the model's bindings, and Sparta's shape invariant
  // and iteration.
  void check(int i, const std::string& op, Findings& findings) {
    const Inspected cpp = SpartaTree<Key, Value>::inspect(
        m_cpp[i],
        [](const auto& leaf) { return leaf.value(); },
        [](const auto& leaf) { return Value::is_default_value(leaf.value()); });
    std::string at = at_step(m_step, op) + "; checked m" + std::to_string(i);
    if (!cpp.broken) {
      Bindings iterated;
      for (const auto& [k, v] : m_cpp[i]) {
        iterated.emplace_back(k, v);
      }
      check_iteration(iterated, cpp.leaves, m_cpp[i].size(), m_cpp[i].empty(),
                      m_model[i].size(), at, findings);
    }
    const std::string lean = lean_shape(L::shape(Default, shared(m_lean[i])));
    const std::string canonical = canonical_shape(m_model[i]);
    if (record({.cpp = cpp,
                .lean = lean,
                .canonical = canonical,
                .at = std::move(at),
                .values = true},
               findings)) {
      rebuild(i);
    }
  }

  // Restarts tree `i` from its model, so later steps test correct trees.
  void rebuild(int i) {
    m_cpp[i].clear();
    lean_dec(m_lean[i]);
    m_lean[i] = L::empty(Default);
    for (const auto& [k, v] : m_model[i]) {
      m_cpp[i].insert_or_assign(k, v);
      m_lean[i] = L::insert(Default, m_lean[i], k, v);
    }
  }

  std::mt19937_64 m_rng;
  KeyGenerator<Key> m_keys;
  FunctionChoice m_functions;
  long m_step = 0;
  Map m_cpp[kSlots];
  lean_object* m_lean[kSlots];
  Model m_model[kSlots];
};

/*
 * Sets.
 */

template <typename Key>
class SetTest {
  using Set = sparta::PatriciaTreeSet<Key>;
  using Model = std::set<Key>;
  using L = Lean<Key>;
  static constexpr int kSlots = 6;

 public:
  explicit SetTest(uint64_t seed) : m_rng(seed), m_keys(m_rng) {
    initialize_lean_once();
    for (auto& t : m_lean) {
      t = L::set_empty(0);
    }
  }

  ~SetTest() {
    for (auto& t : m_lean) {
      lean_dec(t);
    }
  }

  void run(long steps, Findings& findings) {
    for (m_step = 1; m_step <= steps; ++m_step) {
      step(findings);
    }
  }

 private:
  enum class Op {
    Insert,
    Remove,
    Union,
    Intersection,
    Difference,
    EraseMatching,
    Assign,
    Filter,
    Clear,
    Compare
  };

  // Each operation is drawn as often as it appears here.
  static constexpr std::array kOps{
      Op::Insert, Op::Insert,       Op::Insert,     Op::Remove,
      Op::Union,  Op::Intersection, Op::Difference, Op::EraseMatching,
      Op::Assign, Op::Filter,       Op::Clear,      Op::Compare,
  };

  void step(Findings& findings) {
    const int dst = static_cast<int>(m_rng() % kSlots);
    const int src = static_cast<int>(m_rng() % kSlots);
    const Key k = m_keys.next();
    Set& cpp = m_cpp[dst];
    lean_object*& lean = m_lean[dst];
    Model& model = m_model[dst];
    const Model before_src = m_model[src];
    std::ostringstream op;
    switch (kOps[m_rng() % kOps.size()]) {
    case Op::Insert:
      op << "s" << dst << ".insert(" << k << ")";
      cpp.insert(k);
      lean = L::set_insert(lean, k);
      model.insert(k);
      break;
    case Op::Remove:
      op << "s" << dst << ".remove(" << k << ")";
      cpp.remove(k);
      lean = L::set_remove(lean, k);
      model.erase(k);
      break;
    case Op::Union:
      op << "s" << dst << ".union_with(s" << src << ")";
      cpp.union_with(m_cpp[src]);
      lean = L::set_union(lean, shared(m_lean[src]));
      model.insert(before_src.begin(), before_src.end());
      break;
    case Op::Intersection:
      op << "s" << dst << ".intersection_with(s" << src << ")";
      cpp.intersection_with(m_cpp[src]);
      lean = L::set_inter(lean, shared(m_lean[src]));
      std::erase_if(model, [&](Key x) { return !before_src.contains(x); });
      break;
    case Op::Difference:
      op << "s" << dst << ".difference_with(s" << src << ")";
      cpp.difference_with(m_cpp[src]);
      lean = L::set_diff(lean, shared(m_lean[src]));
      std::erase_if(model, [&](Key x) { return before_src.contains(x); });
      break;
    case Op::EraseMatching: {
      const Key mask = m_keys.next();
      op << "s" << dst << ".erase_all_matching(" << mask << ")";
      const bool changed = cpp.erase_all_matching(mask);
      lean = L::set_erase_matching(lean, mask);
      const auto erased =
          std::erase_if(model, [mask](Key x) { return (x & mask) != 0; });
      expect_changed(changed, erased != 0, at_step(m_step, op.str()), findings);
      break;
    }
    case Op::Assign:
      op << "s" << dst << " = s" << src;
      cpp = m_cpp[src];
      replace(lean, shared(m_lean[src]));
      model = before_src;
      break;
    case Op::Filter: {
      const auto pid = static_cast<uint8_t>(m_rng() % 3);
      op << "s" << dst << ".filter(p" << static_cast<int>(pid) << ")";
      cpp.filter([pid](Key x) { return keep_binding(pid, x, 0); });
      lean = L::set_filter(pid, lean);
      std::erase_if(model, [pid](Key x) { return !keep_binding(pid, x, 0); });
      break;
    }
    case Op::Clear:
      op << "s" << dst << ".clear()";
      cpp.clear();
      lean_dec(lean);
      lean = L::set_empty(0);
      model.clear();
      break;
    case Op::Compare:
      compare(dst, src, findings);
      return;
    }
    check_all(op.str(), findings);
  }

  // `contains`, `is_subset_of`, `equals` and the hash against the model.
  void compare(int a, int b, Findings& findings) {
    const Model& ma = m_model[a];
    const Model& mb = m_model[b];
    const bool subset = std::ranges::includes(mb, ma);
    const bool equal = ma == mb;
    const Key k = m_keys.next();
    std::ostringstream what;
    what << "s" << a << " = " << text(ma) << ", s" << b << " = " << text(mb)
         << ", key " << k;
    const std::string at = at_step(m_step, what.str());
    auto expect = [&](bool ok, const char* kind) {
      if (!ok) {
        findings.add(kind, at);
      }
    };
    expect(m_cpp[a].contains(k) == ma.contains(k), "Sparta: contains");
    expect(lean_bool(L::set_contains(shared(m_lean[a]), k)) == ma.contains(k),
           "Lean: contains");
    expect(m_cpp[a].is_subset_of(m_cpp[b]) == subset, "Sparta: is_subset_of");
    expect(lean_bool(L::set_subset(shared(m_lean[a]), shared(m_lean[b]))) ==
               subset,
           "Lean: is_subset_of");
    expect(m_cpp[a].equals(m_cpp[b]) == equal, "Sparta: equals");
    expect(lean_bool(L::set_equal(shared(m_lean[a]), shared(m_lean[b]))) ==
               equal,
           "Lean: equals");
    expect(!equal || m_cpp[a].hash() == m_cpp[b].hash(),
           "Sparta: equal sets with different hashes");
  }

  // After an operation: every tree, because an operation on one tree must
  // not change another tree that shares nodes with it.
  void check_all(const std::string& op, Findings& findings) {
    for (int i = 0; i < kSlots; ++i) {
      check(i, op, findings);
    }
  }

  // Tree `i` after the operation `op`: Sparta's and Lean's trees against the
  // canonical tree for the model's elements, and Sparta's shape invariant
  // and iteration.
  void check(int i, const std::string& op, Findings& findings) {
    const Inspected cpp = SpartaTree<Key, sparta::pt_core::EmptyValue>::inspect(
        m_cpp[i],
        [](const auto&) { return 0u; },
        [](const auto&) { return false; });
    std::string at = at_step(m_step, op) + "; checked s" + std::to_string(i);
    if (!cpp.broken) {
      Bindings iterated;
      for (Key x : m_cpp[i]) {
        iterated.emplace_back(x, 0);
      }
      check_iteration(iterated, cpp.leaves, m_cpp[i].size(), m_cpp[i].empty(),
                      m_model[i].size(), at, findings);
    }
    const std::string lean = lean_shape(L::set_shape(shared(m_lean[i])));
    const std::string canonical = canonical_shape(m_model[i]);
    if (record({.cpp = cpp,
                .lean = lean,
                .canonical = canonical,
                .at = std::move(at),
                .values = false},
               findings)) {
      rebuild(i);
    }
  }

  // Restarts tree `i` from its model, so later steps test correct trees.
  void rebuild(int i) {
    m_cpp[i].clear();
    lean_dec(m_lean[i]);
    m_lean[i] = L::set_empty(0);
    for (Key x : m_model[i]) {
      m_cpp[i].insert(x);
      m_lean[i] = L::set_insert(m_lean[i], x);
    }
  }

  // The canonical tree for the elements of `model`, built by Lean's plain
  // insertion (`Tree.alter`, no shortcuts): every correct tree with these
  // elements has this shape.
  static std::string canonical_shape(const Model& model) {
    lean_object* tree = L::set_empty(0);
    for (Key x : model) {
      tree = L::set_ref_insert(tree, x);
    }
    return lean_shape(L::set_shape(tree));
  }

  std::mt19937_64 m_rng;
  KeyGenerator<Key> m_keys;
  long m_step = 0;
  Set m_cpp[kSlots];
  lean_object* m_lean[kSlots];
  Model m_model[kSlots];
};

constexpr std::array<uint64_t, 4> kSeeds{1, 2, 3, 4};
constexpr long kSteps = 20000;

// Runs `Test` on every seed and fails on any disagreement, with a report for
// each seed that has one.
template <typename Test>
void run_all() {
  for (uint64_t seed : kSeeds) {
    Findings findings;
    Test(seed).run(kSteps, findings);
    const std::string report = findings.report();
    EXPECT_TRUE(report.empty()) << "seed " << seed << ":\n" << report;
  }
}

} // namespace

TEST(PatriciaTreeDifferentialTest, maps32BottomDefault) {
  run_all<MapTest<uint32_t, 0>>();
}

TEST(PatriciaTreeDifferentialTest, maps64BottomDefault) {
  run_all<MapTest<uint64_t, 0>>();
}

TEST(PatriciaTreeDifferentialTest, maps32TopDefault) {
  run_all<MapTest<uint32_t, kAllOnes>>();
}

TEST(PatriciaTreeDifferentialTest, maps64TopDefault) {
  run_all<MapTest<uint64_t, kAllOnes>>();
}

TEST(PatriciaTreeDifferentialTest, sets32) { run_all<SetTest<uint32_t>>(); }

TEST(PatriciaTreeDifferentialTest, sets64) { run_all<SetTest<uint64_t>>(); }
