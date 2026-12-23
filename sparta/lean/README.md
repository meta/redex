# LeanSparta

Sparta's Patricia trees in Lean 4, with machine-checked proofs.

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
  top or the bottom of the value order; `is_subset_of` and equality decide
  what they say;
- two well-formed trees with the same contents are the same tree, and
  iteration lists each binding exactly once.

| Operation | Theorems |
|---|---|
| `alter` (insert, remove, update) | `find?_alter`, `WF_alter` |
| `union`, `inter`, `diff` | `find?_union`, `find?_inter`, `find?_diff`, `WF_union`, `WF_inter`, `WF_diff` |
| `filter`, `transform`, `eraseMatching` | `find?_filter`, `find?_transform`, `find?_eraseMatching`, and their `WF_` theorems |
| `leq`, `subset`, `equal` | `leq_spec`, `subset_spec`, `equal_spec`, `equal_iff_eq` |
| shape | `Tree.ext` |
| iteration | `mem_toList`, `toList_keys_distinct`, `fold_eq_foldl`, `size_eq_length_toList` |

`Audit.lean` pins the statement of each of these theorems and the
definitions it names. It checks that every declaration of every module rests
only on Lean's standard axioms `propext`, `Classical.choice` and
`Quot.sound` (no `sorry`, no native code), that none runs code the kernel
never checked, and that Lean's kernel accepts each of them again. It also
checks that the kernel rejects a corrupted proof, and that `LeanSparta.lean`
imports every module, so that the audit sees them all.

## What is modeled, and what is not

The model follows the walk of each operation, so it builds the same trees
as Sparta: the same keys and values, in the same shape. It does not model:

- Sparta's shortcuts for subtrees that both operands hold as the same node,
  and which nodes a result reuses;
- calls of the combining function for a key that only one tree holds. In
  some tree shapes Sparta's maps call it with the default for the missing
  value; the model gives the result that call has when the default is an
  identity (union) or absorbing (difference), the laws Sparta's header asks
  for (`unionOpt`, `diffOpt`);
- the Booleans that Sparta's `transform` and `erase_all_matching` return,
  `reference_equals`, and Sparta's hash function;
- the key that Sparta's `leq` passes to its comparison, and the pointer and
  hash comparisons with which `leq` and equality stop early;
- the separate walk of Sparta's `is_subset_of`, which the model computes as
  a `leq`;
- key types other than `UInt32` and `UInt64`, such as Sparta's pointer
  keys.

## What is assumed

- Lean's kernel and compiler.
- That the trees here are Sparta's trees: no proof covers the C++.

## Layout

| File | Contents |
|---|---|
| `LeanSparta/Bits.lean`, `LeanSparta/Key.lean` | bit-vector facts, and keys of any width |
| `LeanSparta/Tree.lean` | the tree operations |
| `LeanSparta/Tree/*.lean` | their proofs |
| `Audit.lean` | the audit |

## Build

```
buck2 build fbsource//xplat/sparta/lean:LeanSparta
buck2 test fbsource//xplat/sparta/lean:audit
```

With Lake, using the toolchain's installation directory:

```
buck2 build fbsource//third-party/lean-toolchain/4.35.0:stage1-dist
cd xplat/sparta/lean
PATH=<stage1-dist>/bin:$PATH lake build
```
