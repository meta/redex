/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Differential test of Sparta's IntervalDomain against LeanSparta.
//
// LeanSparta's `Interval` (LeanSparta/Interval/*.lean) models
// `IntervalDomain<Num>` for signed `Num`, and its theorems say what each
// operation means. This test builds the same intervals with the C++ header
// and with the compiled Lean model, through the C interface of
// test/LeanSpartaIntervalExport.lean, runs the same operations on both and
// checks that the results store the same two bounds.
//
// Both sides build intervals only through the public constructors:
// `finite`, `bounded_below`, `bounded_above`, `top`, `bottom`, `high`, `low`
// and the default constructor. For each of `int8_t`, `int32_t` and `int64_t`
// the test takes every ordered pair of constructor calls on a grid of
// boundary values; for `int32_t` and `int64_t` also random pairs from fixed
// seeds, with bounds often drawn from the same boundary values. Each test case
// counts, per operation, the inputs on which the two sides differ, and prints
// the first few.

#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include <gtest/gtest.h>
#include <lean/lean.h>

#include <sparta/IntervalDomain.h>

#include "LeanRuntime.h"

namespace {

// The C interface of test/LeanSpartaIntervalExport.lean for bounds of W bits,
// each passed as the unsigned integer with the same bits. Every function
// takes ownership of its lean_object arguments.
#define LEANSPARTA_INTERVAL_DECLARE(W, Bits)                 \
  lean_object* lspi##W##_make(uint8_t, Bits, Bits);          \
  uint8_t lspi##W##_accepts(uint8_t, Bits, Bits);            \
  lean_object* lspi##W##_add(lean_object*, lean_object*);    \
  lean_object* lspi##W##_add_num(lean_object*, Bits);        \
  lean_object* lspi##W##_join(lean_object*, lean_object*);   \
  lean_object* lspi##W##_meet(lean_object*, lean_object*);   \
  lean_object* lspi##W##_widen(lean_object*, lean_object*);  \
  lean_object* lspi##W##_narrow(lean_object*, lean_object*); \
  uint8_t lspi##W##_is_bottom(lean_object*);                 \
  uint8_t lspi##W##_is_top(lean_object*);                    \
  uint8_t lspi##W##_leq(lean_object*, lean_object*);         \
  uint8_t lspi##W##_equals(lean_object*, lean_object*);      \
  Bits lspi##W##_lower(lean_object*);                        \
  Bits lspi##W##_upper(lean_object*);

extern "C" {
lean_object* initialize_LeanSpartaIntervalExport(uint8_t builtin);
LEANSPARTA_INTERVAL_DECLARE(8, uint8_t)
LEANSPARTA_INTERVAL_DECLARE(32, uint32_t)
LEANSPARTA_INTERVAL_DECLARE(64, uint64_t)
}

#define LEANSPARTA_INTERVAL_BIND(W, Bits)                \
  using Unsigned = Bits;                                 \
  static constexpr auto make = lspi##W##_make;           \
  static constexpr auto accepts = lspi##W##_accepts;     \
  static constexpr auto add = lspi##W##_add;             \
  static constexpr auto add_num = lspi##W##_add_num;     \
  static constexpr auto join = lspi##W##_join;           \
  static constexpr auto meet = lspi##W##_meet;           \
  static constexpr auto widen = lspi##W##_widen;         \
  static constexpr auto narrow = lspi##W##_narrow;       \
  static constexpr auto is_bottom = lspi##W##_is_bottom; \
  static constexpr auto is_top = lspi##W##_is_top;       \
  static constexpr auto leq = lspi##W##_leq;             \
  static constexpr auto equals = lspi##W##_equals;       \
  static constexpr auto lower = lspi##W##_lower;         \
  static constexpr auto upper = lspi##W##_upper;

template <typename Num>
struct Lean;

template <>
struct Lean<int8_t> {
  LEANSPARTA_INTERVAL_BIND(8, uint8_t)
};

template <>
struct Lean<int32_t> {
  LEANSPARTA_INTERVAL_BIND(32, uint32_t)
};

template <>
struct Lean<int64_t> {
  LEANSPARTA_INTERVAL_BIND(64, uint64_t)
};

void initialize_lean_once() {
  lean_sparta_test::initialize_lean_once(initialize_LeanSpartaIntervalExport);
}

// The bits of a signed bound as the interface passes them, and back.
// `abiCastsSignedBounds` checks that Lean reads them as the same integers.
template <typename Num>
typename Lean<Num>::Unsigned to_bits(Num x) {
  return std::bit_cast<typename Lean<Num>::Unsigned>(x);
}

template <typename Num>
Num from_bits(typename Lean<Num>::Unsigned x) {
  return std::bit_cast<Num>(x);
}

// One reference to a Lean interval.
class LeanInterval {
 public:
  explicit LeanInterval(lean_object* object) : m_object(object) {}
  LeanInterval(LeanInterval&&) = delete;
  LeanInterval(const LeanInterval&) = delete;
  LeanInterval& operator=(const LeanInterval&) = delete;
  LeanInterval& operator=(LeanInterval&&) = delete;
  ~LeanInterval() {
    if (m_object != nullptr) {
      lean_dec(m_object);
    }
  }

  // A new reference, for a Lean function that consumes its argument.
  lean_object* shared() const {
    lean_inc(m_object);
    return m_object;
  }

 private:
  lean_object* m_object;
};

// The public constructors. test/LeanSpartaIntervalExport.lean's `make`
// numbers them the same way; the two must change together.
enum class Kind : uint8_t {
  Finite = 0,
  BoundedBelow = 1,
  BoundedAbove = 2,
  Top = 3,
  Bottom = 4,
  High = 5,
  Low = 6,
  Default = 7,
};

constexpr std::array kNullaryKinds{Kind::Top, Kind::Bottom, Kind::High,
                                   Kind::Low, Kind::Default};

template <typename Num>
constexpr Num kMin = std::numeric_limits<Num>::min();
template <typename Num>
constexpr Num kMax = std::numeric_limits<Num>::max();

// A constructor call: `lb` and `ub` are its arguments, where it takes them.
template <typename Num>
struct ConstructorCall {
  Kind kind;
  Num lb;
  Num ub;
};

// Whether the Lean constructor's proof arguments exist for the call. The C++
// runtime checks must accept exactly these calls, which
// `constructorChecksAgree` checks.
template <typename Num>
bool accepted(const ConstructorCall<Num>& call) {
  return Lean<Num>::accepts(static_cast<uint8_t>(call.kind),
                            to_bits(call.lb),
                            to_bits(call.ub)) != 0;
}
template <typename Num>
sparta::IntervalDomain<Num> build_cpp(const ConstructorCall<Num>& call) {
  using Domain = sparta::IntervalDomain<Num>;
  switch (call.kind) {
  case Kind::Finite:
    return Domain::finite(call.lb, call.ub);
  case Kind::BoundedBelow:
    return Domain::bounded_below(call.lb);
  case Kind::BoundedAbove:
    return Domain::bounded_above(call.ub);
  case Kind::Top:
    return Domain::top();
  case Kind::Bottom:
    return Domain::bottom();
  case Kind::High:
    return Domain::high();
  case Kind::Low:
    return Domain::low();
  case Kind::Default:
    return Domain();
  }
  std::abort();
}

template <typename Num>
LeanInterval build_lean(const ConstructorCall<Num>& call) {
  return LeanInterval(Lean<Num>::make(
      static_cast<uint8_t>(call.kind), to_bits(call.lb), to_bits(call.ub)));
}

template <typename Num>
std::string describe(const ConstructorCall<Num>& call) {
  // Unary plus prints `int8_t` as a number, not a character.
  std::ostringstream out;
  switch (call.kind) {
  case Kind::Finite:
    out << "finite(" << +call.lb << ", " << +call.ub << ")";
    break;
  case Kind::BoundedBelow:
    out << "bounded_below(" << +call.lb << ")";
    break;
  case Kind::BoundedAbove:
    out << "bounded_above(" << +call.ub << ")";
    break;
  case Kind::Top:
    out << "top()";
    break;
  case Kind::Bottom:
    out << "bottom()";
    break;
  case Kind::High:
    out << "high()";
    break;
  case Kind::Low:
    out << "low()";
    break;
  case Kind::Default:
    out << "IntervalDomain()";
    break;
  }
  return out.str();
}

// The two stored bounds of a Lean interval, `{lb, ub}`.
template <typename Num>
std::string describe(const LeanInterval& lean) {
  std::ostringstream out;
  out << "{" << +from_bits<Num>(Lean<Num>::lower(lean.shared())) << ", "
      << +from_bits<Num>(Lean<Num>::upper(lean.shared())) << "}";
  return out.str();
}

// How a C++ result differs from the Lean one, or the empty string when both
// store the same interval. A bottom result must be stored as `bottom()`,
// `{MAX, MIN}`, on both sides.
template <typename Num>
std::string difference(const sparta::IntervalDomain<Num>& cpp,
                       const LeanInterval& lean) {
  using Domain = sparta::IntervalDomain<Num>;
  using L = Lean<Num>;
  if (cpp.is_bottom() != (L::is_bottom(lean.shared()) != 0)) {
    return "is_bottom() differs";
  }
  if (cpp.is_top() != (L::is_top(lean.shared()) != 0)) {
    return "is_top() differs";
  }
  const Num lean_lb = from_bits<Num>(L::lower(lean.shared()));
  const Num lean_ub = from_bits<Num>(L::upper(lean.shared()));
  if (cpp.is_bottom()) {
    // The C++ fields are private, and the accessors refuse bottom. Joining
    // bottom with low() gives {MIN, its upper field}, and with high()
    // {its lower field, MAX}, neither of them bottom; so these show that the
    // C++ stores {MAX, MIN}.
    Domain with_low = cpp;
    with_low.join_with(Domain::low());
    Domain with_high = cpp;
    with_high.join_with(Domain::high());
    if (with_low.upper_bound() != kMin<Num> ||
        with_high.lower_bound() != kMax<Num>) {
      return "C++ bottom is not {MAX, MIN}";
    }
    return lean_lb == kMax<Num> && lean_ub == kMin<Num>
               ? ""
               : "Lean bottom is not {MAX, MIN}";
  }
  if (cpp.lower_bound() != lean_lb || cpp.upper_bound() != lean_ub) {
    return "bounds differ";
  }
  return "";
}

// For each operation, how many inputs it ran on and on which the two sides
// differed, with the first few of those.
class Report {
 public:
  void check(const std::string& operation,
             const std::string& inputs,
             bool same,
             const std::string& detail) {
    Counts& counts = m_operations[operation];
    ++counts.runs;
    if (!same) {
      if (++counts.mismatches <= kExamples) {
        counts.examples += "  " + inputs + ": " + detail + "\n";
      }
    }
  }

  template <typename Num>
  void compare(const std::string& operation,
               const std::string& inputs,
               const sparta::IntervalDomain<Num>& cpp,
               const LeanInterval& lean) {
    const std::string diff = difference(cpp, lean);
    std::ostringstream detail;
    if (!diff.empty()) {
      detail << diff << ": C++ " << cpp << ", Lean " << describe<Num>(lean);
    }
    check(operation, inputs, diff.empty(), detail.str());
  }

  // How many inputs `operation` ran on.
  size_t runs(const std::string& operation) const {
    const auto it = m_operations.find(operation);
    return it == m_operations.end() ? 0 : it->second.runs;
  }

  // Checks that each of `operations` ran on `runs` inputs, so that a change to
  // the test cannot drop an operation unnoticed.
  void expect_runs(const std::vector<std::string>& operations,
                   size_t runs) const {
    for (const auto& operation : operations) {
      EXPECT_EQ(this->runs(operation), runs) << operation;
    }
  }

  void expect_no_mismatches() const {
    for (const auto& [operation, counts] : m_operations) {
      EXPECT_EQ(counts.mismatches, size_t{0})
          << operation << ": " << counts.mismatches << " of " << counts.runs
          << " inputs differ, among them:\n"
          << counts.examples;
    }
  }

 private:
  static constexpr size_t kExamples = 5;
  struct Counts {
    size_t runs = 0;
    size_t mismatches = 0;
    std::string examples;
  };
  std::map<std::string, Counts> m_operations;
};

// The two answers to a yes-or-no query, for a mismatch report.
std::string answers(bool cpp, bool lean) {
  return std::string("C++ ") + (cpp ? "true" : "false") + ", Lean " +
         (lean ? "true" : "false");
}

// An in-place lattice operation `a.op(b)` of IntervalDomain, with the C
// interface function that runs it in Lean.
template <typename Num>
struct LatticeOperation {
  using Domain = sparta::IntervalDomain<Num>;
  const char* in_place_name;
  void (Domain::*in_place)(const Domain&);
  // The base class's copying wrapper, which copies `*this` and calls
  // `in_place` on the copy.
  const char* copying_name;
  Domain (Domain::*copying)(const Domain&) const;
  lean_object* (*lean)(lean_object*, lean_object*);
};

template <typename Num>
constexpr std::array<LatticeOperation<Num>, 4> lattice_operations() {
  using Domain = sparta::IntervalDomain<Num>;
  using L = Lean<Num>;
  return {{
      {"join_with", &Domain::join_with, "join", &Domain::join, L::join},
      {"meet_with", &Domain::meet_with, "meet", &Domain::meet, L::meet},
      {"widen_with", &Domain::widen_with, "widening", &Domain::widening,
       L::widen},
      {"narrow_with", &Domain::narrow_with, "narrowing", &Domain::narrowing,
       L::narrow},
  }};
}

// Checks the constructor itself, `set_to_bottom()`, `set_to_top()`, `a + a`, `a
// += a`, `a.leq(a)`, `a.equals(a)`, `a += k` for each `k`, and each lattice
// operation of `a` with itself, in place and through its copying wrapper.
template <typename Num>
void check_one(const ConstructorCall<Num>& call,
               const std::vector<Num>& scalars,
               Report& report) {
  using Domain = sparta::IntervalDomain<Num>;
  using L = Lean<Num>;
  const Domain a = build_cpp(call);
  const LeanInterval lean_a = build_lean(call);
  const std::string input = describe(call);

  report.compare("constructor", input, a, lean_a);

  Domain bottom = a;
  bottom.set_to_bottom();
  report.compare("set_to_bottom()",
                 input,
                 bottom,
                 build_lean(ConstructorCall<Num>{Kind::Bottom, 0, 0}));
  Domain top = a;
  top.set_to_top();
  report.compare("set_to_top()",
                 input,
                 top,
                 build_lean(ConstructorCall<Num>{Kind::Top, 0, 0}));

  // The operations with the same object as both operands.
  const LeanInterval lean_self_sum(L::add(lean_a.shared(), lean_a.shared()));
  report.compare("a + a", input, a + a, lean_self_sum);
  Domain self_sum = a;
  self_sum += self_sum;
  report.compare("a += a", input, self_sum, lean_self_sum);
  const bool lean_self_leq = L::leq(lean_a.shared(), lean_a.shared()) != 0;
  report.check("a.leq(a)",
               input,
               a.leq(a) == lean_self_leq,
               answers(a.leq(a), lean_self_leq));
  const bool lean_self_equals =
      L::equals(lean_a.shared(), lean_a.shared()) != 0;
  report.check("a.equals(a)",
               input,
               a.equals(a) == lean_self_equals,
               answers(a.equals(a), lean_self_equals));

  for (const Num k : scalars) {
    Domain sum = a;
    sum += k;
    std::ostringstream inputs;
    inputs << input << " += " << +k;
    report.compare("a += Num",
                   inputs.str(),
                   sum,
                   LeanInterval(L::add_num(lean_a.shared(), to_bits(k))));
  }

  // `result` is also the argument, so this checks each in-place operation
  // on the object itself rather than on an equal copy.
  for (const auto& operation : lattice_operations<Num>()) {
    const LeanInterval lean_result(
        operation.lean(lean_a.shared(), lean_a.shared()));
    Domain result = a;
    (result.*operation.in_place)(result);
    report.compare(std::string("a.") + operation.in_place_name + "(a)",
                   input,
                   result,
                   lean_result);
    report.compare(std::string("a.") + operation.copying_name + "(a)",
                   input,
                   (a.*operation.copying)(a),
                   lean_result);
  }
}

// Checks both constructors, `leq`, `equals`, `==`, `!=`, `a + b`, `a += b`
// and its return, and each lattice operation in place and copied.
template <typename Num>
void check_pair(const ConstructorCall<Num>& call_a,
                const ConstructorCall<Num>& call_b,
                Report& report) {
  using Domain = sparta::IntervalDomain<Num>;
  using L = Lean<Num>;
  const Domain a = build_cpp(call_a);
  const Domain b = build_cpp(call_b);
  const LeanInterval lean_a = build_lean(call_a);
  const LeanInterval lean_b = build_lean(call_b);
  const std::string inputs = describe(call_a) + ", " + describe(call_b);

  const bool cpp_leq = a.leq(b);
  const bool lean_leq = L::leq(lean_a.shared(), lean_b.shared()) != 0;
  report.check("leq", inputs, cpp_leq == lean_leq, answers(cpp_leq, lean_leq));
  const bool cpp_equals = a.equals(b);
  const bool lean_equals = L::equals(lean_a.shared(), lean_b.shared()) != 0;
  report.check("equals",
               inputs,
               cpp_equals == lean_equals,
               answers(cpp_equals, lean_equals));
  // The base class's `operator==` and `operator!=`, which call `equals`.
  report.check(
      "a == b", inputs, (a == b) == lean_equals, answers(a == b, lean_equals));
  report.check("a != b",
               inputs,
               (a != b) == !lean_equals,
               answers(a != b, !lean_equals));

  report.compare("constructor of b", describe(call_b), b, lean_b);

  const LeanInterval lean_sum(L::add(lean_a.shared(), lean_b.shared()));
  report.compare("a + b", inputs, a + b, lean_sum);
  Domain sum = a;
  const Domain& returned = (sum += b);
  report.compare("a += b", inputs, sum, lean_sum);
  report.check(
      "a += b returns a", inputs, &returned == &sum, "returns another object");

  for (const auto& operation : lattice_operations<Num>()) {
    const LeanInterval lean_result(
        operation.lean(lean_a.shared(), lean_b.shared()));
    Domain result = a;
    (result.*operation.in_place)(b);
    report.compare(std::string("a.") + operation.in_place_name + "(b)",
                   inputs,
                   result,
                   lean_result);
    report.compare(std::string("a.") + operation.copying_name + "(b)",
                   inputs,
                   (a.*operation.copying)(b),
                   lean_result);
  }
}

// The bounds where clamping and the infinite bounds act.
template <typename Num>
std::vector<Num> boundary_values() {
  constexpr Num min = kMin<Num>;
  constexpr Num max = kMax<Num>;
  return {min, Num(min + 1), -2, -1, 0, 1, 2, Num(max - 1), max};
}

// Every constructor call with arguments from `values` that Lean accepts.
// A separate grid check proves the C++ accepts exactly those calls.
template <typename Num>
std::vector<ConstructorCall<Num>> grid_calls(const std::vector<Num>& values) {
  std::vector<ConstructorCall<Num>> calls;
  const auto add_if_accepted = [&calls](const ConstructorCall<Num>& call) {
    if (accepted(call)) {
      calls.push_back(call);
    }
  };
  for (const Num x : values) {
    for (const Num y : values) {
      add_if_accepted({Kind::Finite, x, y});
    }
    add_if_accepted({Kind::BoundedBelow, x, 0});
    add_if_accepted({Kind::BoundedAbove, 0, x});
  }
  for (const Kind kind : kNullaryKinds) {
    calls.push_back({kind, 0, 0});
  }
  return calls;
}

// The boundary values and four values between them.
template <typename Num>
std::vector<Num> grid_values() {
  std::vector<Num> values = boundary_values<Num>();
  values.insert(values.end(),
                {Num(kMin<Num> / 2), Num(-37), Num(42), Num(kMax<Num> / 2)});
  return values;
}

// The names of the checks `check_one` makes once per call.
std::vector<std::string> single_checks() {
  std::vector<std::string> checks{
      "constructor", "set_to_bottom()", "set_to_top()", "a + a",
      "a += a",      "a.leq(a)",        "a.equals(a)"};
  for (const auto& operation : lattice_operations<int8_t>()) {
    checks.push_back(std::string("a.") + operation.in_place_name + "(a)");
    checks.push_back(std::string("a.") + operation.copying_name + "(a)");
  }
  return checks;
}

// The names of the checks `check_pair` makes once per pair.
std::vector<std::string> pair_checks() {
  std::vector<std::string> checks{"leq",    "equals",           "a == b",
                                  "a != b", "constructor of b", "a + b",
                                  "a += b", "a += b returns a"};
  for (const auto& operation : lattice_operations<int8_t>()) {
    checks.push_back(std::string("a.") + operation.in_place_name + "(b)");
    checks.push_back(std::string("a.") + operation.copying_name + "(b)");
  }
  return checks;
}

// Every ordered pair of grid calls, and `a += k` for each grid value.
template <typename Num>
void check_grid() {
  initialize_lean_once();
  const std::vector<Num> values = grid_values<Num>();
  const std::vector<ConstructorCall<Num>> calls = grid_calls(values);
  EXPECT_EQ(calls.size(), size_t{95});
  Report report;
  for (const auto& a : calls) {
    check_one(a, values, report);
    for (const auto& b : calls) {
      check_pair(a, b, report);
    }
  }
  report.expect_runs(single_checks(), 95);
  report.expect_runs(pair_checks(), 9025);
  report.expect_runs({"a += Num"}, 1235);
  report.expect_no_mismatches();
}

// Random constructor calls Lean accepts: one of the three constructors
// that take bounds, or one without, each with probability 1/4. Each bound
// draw picks one of the boundary values with probability 1/2, and any value
// otherwise; a call Lean rejects is drawn again.
template <typename Num>
class ConstructorCallGenerator {
 public:
  explicit ConstructorCallGenerator(uint64_t seed)
      : m_rng(seed), m_boundary(boundary_values<Num>()) {}

  Num bound() {
    if (m_rng() % 2 == 0) {
      return m_boundary[m_rng() % m_boundary.size()];
    }
    return static_cast<Num>(m_rng());
  }

  ConstructorCall<Num> next() {
    Kind kind;
    switch (m_rng() % 4) {
    case 0:
      kind = Kind::Finite;
      break;
    case 1:
      kind = Kind::BoundedBelow;
      break;
    case 2:
      kind = Kind::BoundedAbove;
      break;
    default:
      return {kNullaryKinds[m_rng() % kNullaryKinds.size()], 0, 0};
    }
    ConstructorCall<Num> call;
    do {
      call = {kind, kind == Kind::BoundedAbove ? Num(0) : bound(),
              kind == Kind::BoundedBelow ? Num(0) : bound()};
    } while (!accepted(call));
    return call;
  }

 private:
  std::mt19937_64 m_rng;
  std::vector<Num> m_boundary;
};

template <typename Num>
void check_random_pairs() {
  initialize_lean_once();
  Report report;
  for (const uint64_t seed : {1, 2, 3, 4}) {
    ConstructorCallGenerator<Num> generator(seed);
    for (int i = 0; i < 20000; ++i) {
      const ConstructorCall<Num> a = generator.next();
      const ConstructorCall<Num> b = generator.next();
      check_one(a, {generator.bound(), generator.bound()}, report);
      check_pair(a, b, report);
    }
  }
  report.expect_runs(single_checks(), 80000);
  report.expect_runs(pair_checks(), 80000);
  report.expect_runs({"a += Num"}, 160000);
  report.expect_no_mismatches();
}

// The C++ runtime checks of `finite`, `bounded_below` and `bounded_above`
// accept exactly the calls the Lean constructors have proof arguments for,
// on every call with arguments from the grid values.
template <typename Num>
void check_constructor_checks() {
  initialize_lean_once();
  const std::vector<Num> values = grid_values<Num>();
  Report report;
  for (const Kind kind :
       {Kind::Finite, Kind::BoundedBelow, Kind::BoundedAbove}) {
    for (const Num x : values) {
      for (const Num y : values) {
        const ConstructorCall<Num> call{kind, x, y};
        bool cpp_accepts = true;
        try {
          (void)build_cpp(call);
        } catch (const sparta::invalid_argument&) {
          cpp_accepts = false;
        }
        const bool lean_accepts = accepted(call);
        report.check("constructor checks",
                     describe(call),
                     cpp_accepts == lean_accepts,
                     answers(cpp_accepts, lean_accepts));
      }
    }
  }
  report.expect_runs({"constructor checks"}, 3 * 13 * 13);
  report.expect_no_mismatches();
}

// The interface passes `MIN`, -1 and `MAX` in both directions with the bits
// Lean reads as the same signed integers.
template <typename Num>
void check_abi() {
  initialize_lean_once();
  using L = Lean<Num>;
  const LeanInterval top = build_lean(ConstructorCall<Num>{Kind::Top, 0, 0});
  EXPECT_EQ(from_bits<Num>(L::lower(top.shared())), kMin<Num>);
  EXPECT_EQ(from_bits<Num>(L::upper(top.shared())), kMax<Num>);
  const LeanInterval minus_one =
      build_lean(ConstructorCall<Num>{Kind::Finite, -1, -1});
  EXPECT_EQ(L::lower(minus_one.shared()),
            std::numeric_limits<typename L::Unsigned>::max());
  EXPECT_EQ(from_bits<Num>(L::upper(minus_one.shared())), -1);
  EXPECT_EQ(to_bits(kMin<Num>),
            typename L::Unsigned(1) << (8 * sizeof(Num) - 1));
  const LeanInterval low =
      build_lean(ConstructorCall<Num>{Kind::BoundedAbove, 0, kMin<Num>});
  EXPECT_EQ(L::is_bottom(low.shared()), 0);
  EXPECT_EQ(from_bits<Num>(L::upper(low.shared())), kMin<Num>);
  const LeanInterval high =
      build_lean(ConstructorCall<Num>{Kind::BoundedBelow, kMax<Num>, 0});
  EXPECT_EQ(L::is_bottom(high.shared()), 0);
  EXPECT_EQ(from_bits<Num>(L::lower(high.shared())), kMax<Num>);
}

} // namespace

TEST(IntervalDifferentialTest, abiCastsSignedBounds) {
  check_abi<int8_t>();
  check_abi<int32_t>();
  check_abi<int64_t>();
}

TEST(IntervalDifferentialTest, constructorChecksAgree) {
  check_constructor_checks<int8_t>();
  check_constructor_checks<int32_t>();
  check_constructor_checks<int64_t>();
}

TEST(IntervalDifferentialTest, int8Grid) { check_grid<int8_t>(); }

TEST(IntervalDifferentialTest, int32Grid) { check_grid<int32_t>(); }

TEST(IntervalDifferentialTest, int64Grid) { check_grid<int64_t>(); }

TEST(IntervalDifferentialTest, int32RandomPairs) {
  check_random_pairs<int32_t>();
}

TEST(IntervalDifferentialTest, int64RandomPairs) {
  check_random_pairs<int64_t>();
}
