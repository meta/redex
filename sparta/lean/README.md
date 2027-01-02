# LeanSparta

Sparta's Patricia-tree maps and sets, and its `IntervalDomain`, in Lean 4,
with machine-checked proofs, and differential tests that compare them with
Sparta's C++ in CI.

## Why a second implementation

Lean checks proofs about Lean code; it cannot prove anything about C++. So
this package implements Sparta's trees again, in Lean, transcribing the walk
of each operation in `PatriciaTreeCore.h` (`merge_trees`,
`intersect_trees`, `diff_trees`, `update_leaf_by_key` and the others) case
by case, and proves that implementation correct for every well-formed tree
and every combining function. Sparta's C++ stays the code that runs; nothing
in it depends on this package. Redex's Sparta analyses keep their state in
these trees, so a proven model of them is the base for later proven checks
of analysis results. This is verification-guided development, as AWS did
for its Cedar authorization language: a proven model in a proof language,
compared with the production code by tests rather than by proofs.

The link here is `test/DifferentialTest.cpp`. In CI it runs Sparta's
`PatriciaTreeMap` and `PatriciaTreeSet` and the compiled `Map` and `Set`
side by side on random operations, and after every step compares their
contents and their exact tree shapes. Patricia trees with equal contents
have equal shapes, so a matching shape pins the C++ to the proven trees.
The two must change together only when results or the contract change: a
C++ change that keeps every result (a speedup, more node reuse) needs no
Lean change; one that changes a result fails the test once its random
operations reach the change, until the C++ or the Lean model and its
proofs are fixed. A change to the conditions on combining
functions changes `PatriciaTreeMap.h`, `LeanSparta/Contracts.lean` and
`Audit.lean` together. Sparta's Rust crate has its own trees and is not
part of the test yet, so they are neither proven nor tested against this
model.

## What is proven

For keys of 32 or 64 bits (`UInt32`, `UInt64`, or any other type with a
`PatriciaKey` instance):

- every operation keeps the shape invariant Sparta assumes (`Tree.WF`):
  each branch tests one bit, every key under a branch agrees with the
  branch's prefix on the bits below that bit and sits on the side the bit
  selects, and no branch has an empty child;
- every operation is specified by the value of each key in its result, in
  terms of `find?`, the lookup that serves as the model: insert, remove and
  update; union, intersection and difference; filter, transform and
  `erase_all_matching`. These plain operations need no law of the combining
  function;
- `leq` compares each key's values, with a missing key standing for the
  top or the bottom of the value order, as the map's value interface
  (`ValueInterface`) says; `is_subset_of` and equality decide what they
  say;
- two well-formed trees with the same contents are the same tree, and
  iteration lists each binding exactly once; `Map.any` answers whether
  some stored binding satisfies a predicate (`Map.any_iff`);
- Sparta's shortcuts for subtrees that both operands hold as the same node,
  and its reuse of unchanged leaves and branches, give the same trees as
  the plain operations (`LeanSparta/Tree/Shared.lean`). This needs a law
  only for the values the left operand stores: `f x x = x` for union and
  intersection, `f x x` the default for difference, and a reflexive `leq`
  or equality;
- `Map` and `Set` wrap the trees as Sparta offers them, and each of their
  operations is specified key by key, by `Map.get` and `Set.contains`. Two
  maps or sets with the same contents are the same map or set (`Map.ext`,
  `Set.ext`), and their `DecidableEq` instances decide equality by
  `equals` (`Map.equals_iff_eq`, `Set.equals_iff_eq`).

The map operations take, as proof arguments, the conditions that
`PatriciaTreeMap.h` states for their combining functions
(`LeanSparta/Contracts.lean`). The default as the identity of union's
function is what makes the union of maps key by key (`Map.get_unionWith`).
Difference also takes the default absorbing from the left, although only the
C++ needs it. `Map.leq` takes the order of the values and the kind of the
default from a `ValueInterface`, which `LeanSparta/Contracts.lean` also
defines.

| Operation | Theorems |
|---|---|
| `alter` (insert, remove, update) | `find?_alter`, `WF_alter` |
| `union`, `inter`, `diff` | `find?_union`, `find?_inter`, `find?_diff`, `WF_union`, `WF_inter`, `WF_diff` |
| `filter`, `transform`, `eraseMatching` | `find?_filter`, `find?_transform`, `find?_eraseMatching`, and their `WF_` theorems |
| `leq`, `subset`, `equal` | `leq_spec`, `subset_spec`, `equal_spec`, `equal_iff_eq` |
| shape | `Tree.ext` |
| iteration | `mem_toList`, `toList_keys_distinct`, `fold_eq_foldl`, `size_eq_length_toList` |
| shortcuts | `alterS_eq`, `unionS_eq`, `interS_eq`, `diffS_eq`, `leqS_eq`, `subsetS_eq`, `equalS_eq`, `transformS_eq` |
| maps | `Map.get_update` and the other `Map.get_*` theorems, `Map.leq_iff_get`, `Map.equals_iff`, `Map.ext`, `Map.isEmpty_iff` |
| sets | `Set.contains_insert` and the other `Set.contains_*` theorems, `Set.isSubsetOf_iff`, `Set.equals_iff`, `Set.ext`, `Set.isEmpty_iff`, `Set.singleton?_eq_some_iff` |

`Audit.lean` pins the statement of each of these theorems and the
definitions it names, the conditions on combining functions and the value
interface, and the equality instances of maps and sets. It checks
that every declaration of every module rests only on Lean's standard axioms
`propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no native code),
that none compiles to code other than its definition (no `opaque`,
`partial def`, `@[extern]`, `@[csimp]`, `@[init]`, `@[implemented_by]` or
`unsafe`), and that Lean's kernel accepts each declaration again. It also
checks that the kernel rejects a corrupted proof, and that `LeanSparta.lean`
imports every module, so that the audit sees them all.

One thing stays outside the audit. For a recursive definition, Lean
compiles a `partial` copy of its own making (`<definition>._unsafe_rec`),
and compiled code that calls the definition runs that copy. The walk checks
the shape of the copy, not its body, and the kernel's second check skips
it, so the copy is trusted as part of Lean's compiler.

The walk over every declaration, the kernel replay and the check that the
audit imports every module are the library `AuditChecks.lean`
(`:audit-checks`), which any package's audit can run on its own
declarations; the pins and the corrupted-proof check are LeanSparta's own.
`test/AuditChecksTest.lean` (`:audit-checks-test`) checks that the walk
rejects a declaration with `@[init]` and that the import check rejects an
empty module list.

## What is modeled, and what is not

The model follows the walk of each operation, so it builds the same trees
as Sparta: the same keys and values, in the same shape. It does not model:

- which nodes a result reuses: the proofs are about the trees returned. The
  model keeps an existing leaf in places where Sparta does not, and the
  other way around (`LeanSparta/Tree/Shared.lean` lists them);
- calls of the combining function for a key that only one tree holds. In
  some tree shapes Sparta's maps call it with the default for the missing
  value; the model gives the result that call has when the default is an
  identity (union) or absorbing (difference), the laws Sparta's header asks
  for (`unionOpt`, `diffOpt`);
- the Booleans that Sparta's `transform` and `erase_all_matching` return,
  `reference_equals`, and Sparta's hash function (`Set.hash` takes the key
  hash and the combining function as arguments);
- the equality of Sparta's value interface: values are compared with Lean's
  equality, where Sparta uses `ValueInterface::equals`, which may treat
  different values as equal (`ValueInterface` models the order and the
  default's kind, not the equality);
- the key that Sparta's `leq` passes to its comparison, and the pointer and
  hash comparisons with which `leq` and equality stop early;
- the separate walk of Sparta's `is_subset_of`, which the model computes as
  a `leq`;
- key types other than `UInt32` and `UInt64`, such as Sparta's pointer
  keys.

## Intervals

`LeanSparta/Interval` models `IntervalDomain<Num>` for a signed `Num` of any
positive width, as the header has it: the bounds are fixed-width signed
integers; in a non-bottom interval a lower bound of `MIN` and an upper bound
of `MAX` are infinite, while a lower bound of `MAX` and an upper bound of
`MIN` are ordinary; bottom is stored as `{MAX, MIN}`; and `clamped_add`
clamps. `gamma a x` says which integers the interval `a` describes. Proven,
for every positive width:

- each step of `clamped_add` that runs, under the guard that leads to it,
  gives the integer result, and the result is the integer sum clamped to
  `[MIN, MAX]`;
- adding two intervals is sound (`add_sound`), gives the smallest interval
  that holds every sum (`add_least`, and in one equation `add_eq_alpha`) and
  so is monotone (`add_leq_add`), holds exactly the sums for non-bottom
  operands under the conditions of `add_exact`, and is commutative as a
  representation (`add_comm`); adding a value `k` of `Num` (`a += k`) is
  sound (`addNum_sound`) and least for interior `k` (`addNum_least`). What clamping costs is proven too: addition isn't
  exact, associative (at two or more bits) or complete
  (`not_forall_add_exact`, `not_forall_add_assoc`,
  `not_forall_add_complete`);
- every interval is a constructor's result (`eq_constructor`); what each
  constructor describes; that bottom and top each have one representation
  among the intervals; and that an interval has no holes and holds its own
  bounds (`gamma_convex`, `gamma_iff_bounds`);
- `leq` is inclusion of the integers described (`leq_iff`) and a partial
  order with bottom least and top greatest, an interval is determined by
  its integers (`gamma_injective`), and `equals` is equality
  (`equals_iff`), and the base class's `==` is too, while `!=` is its negation;
- every set of integers has a best interval, `alpha`, in a Galois
  connection with `gamma` (`alpha_leq_iff`, `alpha_gamma`). `alpha` is
  mathematics about the model, not a C++ operation;
- join is the least upper bound — `alpha` of the union
  (`join_eq_alpha`) — and meet the greatest lower bound, which keeps
  exactly the integers of both; any family has both bounds too, through
  `alpha` of its union and intersection, empty family included. Widening
  holds both arguments, and each change it makes lowers a rank that runs
  from 3 (bottom) to 0; narrowing lies between the meet and its left
  argument, and each change it makes raises that rank. Either operation,
  fed back as its own left argument against any sequence at all, stops
  changing altogether (`widen_stabilizes`, `narrow_stabilizes`,
  `Lattice.lean`);
- the routine abstract-domain laws beyond those, such as idempotence and
  the identities and absorption of bottom and top (`DomainLaws.lean`).

For `Num` narrower than `int`, the C++ computes in `int` after promotion.
That gives the same values, since no step that runs leaves the range of
`Num`, but no proof covers the C++ itself. The C++ requires signed bounds too, and its
runtime checks throw exceptions, which the model replaces by proof
arguments. Redex's uses are signed: `SignedConstantDomain` constructs an
`IntervalDomain<int64_t>` from its own bounds when a caller asks for one,
and `BlamingAnalysis` counts in `IntervalDomain<int8_t>`.

`test/IntervalDifferentialTest.cpp` runs
`IntervalDomain` and the compiled model side by side, for `int8_t`, `int32_t`
and `int64_t` on every pair of constructor calls on a grid of boundary values,
and for `int32_t` and `int64_t` also on random pairs. It compares the bounds
each result stores and the answers to yes-or-no queries, and checks that the C++
runtime checks accept exactly the constructor calls the Lean has proofs for. The
test fails when a C++ change changes a result it checks on an input it
generates; it does not show that the two sides agree on other inputs or widths.

## What is assumed

- Lean's kernel and compiler. The `Map` and `Set` operations compile to
  the plain tree operations their theorems are about, with no list of
  allowed key or value types, so the compiled code is the proven code; it
  takes none of Sparta's shortcuts.
- That the trees here are Sparta's trees: no proof covers the C++. The
  differential test checks it on random operations, comparing contents and
  shapes after every step.
- That the interval model is Sparta's `IntervalDomain`: no proof covers the
  C++. The interval differential test checks it on its grids and random
  pairs, comparing the stored bounds and the yes-or-no answers of every
  check.

## Layout

| File | Contents |
|---|---|
| `LeanSparta/Bits.lean`, `LeanSparta/Key.lean` | bit-vector facts, and keys of any width |
| `LeanSparta/Tree.lean` | the tree operations |
| `LeanSparta/Tree/*.lean` | their proofs |
| `LeanSparta/Tree/Shared.lean` | Sparta's shortcuts for shared subtrees |
| `Audit.lean`, `AuditChecks.lean` | the audit, and the checks every package's audit runs |
| `test/AuditChecksTest.lean`, `test/AuditInitFixture.lean` | the test that those checks reject what they must |
| `LeanSparta/Contracts.lean` | the conditions on combining functions, and the value interface |
| `LeanSparta/Map.lean`, `LeanSparta/Set.lean` | maps and sets, as Sparta offers them |
| `LeanSparta/Interval/Bounds.lean` | signed bounds and their integer values |
| `LeanSparta/Interval/Basic.lean` | `IntervalDomain`: representation, constructors, meaning |
| `LeanSparta/Interval/Add.lean` | interval addition |
| `LeanSparta/Interval/Lattice.lean`, `LeanSparta/Interval/DomainLaws.lean` | join, meet, widening and narrowing, arbitrary bounds, stabilization, and the abstract-domain laws |
| `test/LeanSpartaExport.lean` | the C interface the differential test calls |
| `test/DifferentialTest.cpp` | the differential test |
| `test/LeanSpartaIntervalExport.lean` | the C interface the interval differential test calls |
| `test/IntervalDifferentialTest.cpp` | the interval differential test |
| `test/LeanRuntime.h` | starts the Lean runtime for both differential tests |

## Build

```
buck2 build fbsource//xplat/sparta/lean:LeanSparta
buck2 test fbsource//xplat/sparta/lean:
```

With Lake, using the toolchain's installation directory:

```
buck2 build fbsource//third-party/lean-toolchain/4.35.0:stage1-dist
cd xplat/sparta/lean
PATH=<stage1-dist>/bin:$PATH lake build
```
