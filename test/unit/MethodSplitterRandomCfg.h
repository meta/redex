/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

// A generator of valid CFG shapes from a small grammar (branches, loops,
// switches, `try`/`catch`), driven by a random seed, for the region splitter's
// property tests (`MethodSplitterRegionHardeningTest.cpp`, which lists the
// properties it checks).
//
// Every generated write stores to a uniquely named static field, so checking
// that no instruction is lost compares the set of names still reached rather
// than a count. It does not catch an instruction that runs twice: a suffix
// split or a switch group may legitimately copy code the host still reaches.
// Generation is deterministic in the random seed: a failure reproduces from the
// seed alone.

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

class DexClass;

namespace method_splitting_test {

// Which shape kinds the generator may emit. Kinds that are off by default let a
// test isolate one interaction, and let a kind whose support is still being
// built stay out of tests that must pass.
struct RandomCfgFeatures {
  bool ifs{true};
  bool loops{true};
  bool switches{true};
  bool tries{true};
  // Emit object construction inside straight-line runs: a `new-instance` and
  // its own `<init>`, adjacent. A region takes such code like any other, and
  // generated bodies check the splits that hold it on shapes nobody wrote by
  // hand. Off by default. `value_pools` also constructs objects, so only a
  // configuration with both off generates no construction.
  bool object_construction{false};
  // Construct about half of those objects the way constructor inlining leaves
  // them after inlining a `Sub.<init>` that only calls `super(...)`: a
  // `new-instance` of `LRandomCfgSub;` initialized by the `<init>` of its
  // superclass `LRandomCfgBase;`. About half of these pass the superclass an
  // argument chosen by a branch, as in `new Sub(p == 0 ? 1 : 2)`, so the
  // object is still uninitialized in the blocks of that branch. A test runs
  // such code with `randomCfgClasses()` in `runSplitter`'s `extra_classes`.
  // Requires `object_construction` (asserted). Off by default.
  bool superclass_init{false};
  // Carry values across blocks. Without this, every write stores one constant
  // defined in the entry block or the parameter, so the parameter is the only
  // value a region can take or return, and typed arguments, typed results and
  // most return shapes are never reached. With it, typed register pools (int,
  // boolean, char, object and wide pairs) are defined in the entry block and
  // redefined in later blocks by constants, arithmetic, `new-instance`, and the
  // `move-result` of external calls, and the marker writes store them. Each
  // pool register only ever holds its one type, so a merge never makes a
  // register unusable. Off by default so a test can isolate it.
  bool value_pools{false};
  // Branch on a register drawn from the pools (or the parameter), with one- and
  // two-register conditions, instead of always on the parameter. Branches on
  // the parameter alone make every condition read the same argument register.
  // Requires `value_pools` (asserted). Off by default.
  bool condition_pools{false};
  // Fraction of blocks marked cold, in [0, 100]. 100 makes the whole method
  // cold, which is a legitimate shape and not the interesting one: with no hot
  // block there is nothing to split out of.
  uint32_t cold_percent{50};
};

struct RandomCfgSpec {
  uint64_t seed{0};
  // Nesting depth of the shape grammar. Depth 0 emits straight-line code.
  uint32_t max_depth{3};
  // Statements per body. The generator draws in [1, max_stmts].
  uint32_t max_stmts{3};
  // Code units per straight-line run. `kOversizeCodeUnits` is the scale at
  // which the net cost model cannot refuse a region; this default is below it.
  uint32_t run_code_units{80};
  // Generation budget, counted in marker writes. The grammar branches
  // exponentially in depth, so a pathological draw would otherwise produce a
  // method large enough to dominate the suite's runtime. Once the budget is
  // spent, every new statement is straight-line code and the open constructs
  // close normally: the budget bounds size but never truncates a structure
  // already emitted.
  uint32_t max_instructions{600};

  RandomCfgFeatures features;
};

// A generated method body plus everything a property needs to check it.
struct RandomCfg {
  // The method body S-expression, ready for `runSplitter` with sig "(I)V".
  std::string code;
  // Every field name the body writes, in emission order. Names are unique, so
  // the names the post-split methods reach tell which writes still run.
  std::vector<std::string> markers;
  // Human-readable shape summary (e.g. "if(loop(straight))"), for failure
  // messages -- a 400-line S-expression does not say what shape it is.
  std::string shape;
  uint64_t seed{0};
};

// Generate one body. Deterministic in `spec`.
RandomCfg generateRandomCfg(const RandomCfgSpec& spec);

// The classes `superclass_init` code names, `LRandomCfgBase;` and its subclass
// `LRandomCfgSub;`: created on the first call in a `RedexContext` and the same
// ones afterwards. Without them, the type checker cannot tell that the one is
// a superclass of the other.
std::vector<DexClass*> randomCfgClasses();

} // namespace method_splitting_test
