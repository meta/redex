/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Key

/-!
# Patricia trees

A Lean version of the trees in `xplat/sparta/include/sparta/PatriciaTreeCore.h`:
Okasaki and Gill's little-endian Patricia trees. A branch `br p m l r` tests
the single bit `m` of a key; every key below it agrees with the prefix `p`
on the bits below `m`; `l` holds the keys whose bit `m` is 0 and `r` those
whose bit `m` is 1. Two prefixes split at their lowest differing bit, as
Sparta's `get_branching_bit` does.

A combining function returns `Option α`, and `none` drops the binding, as
Sparta's `keep_if_non_default` does for the default value. A map built on
these trees (`LeanSparta.Map`) encodes its default as `none`, so it never
stores it.

These are the plain operations, which the proofs in `LeanSparta.Tree.*`
specify against the map model `find?`. `LeanSparta.Tree.Shared` adds
Sparta's shortcuts for shared subtrees and proves them equal to these.
-/

namespace LeanSparta

inductive Tree (K : Type) (α : Type) where
  | nil : Tree K α
  | leaf (k : K) (v : α) : Tree K α
  | br (p m : K) (l r : Tree K α) : Tree K α
  deriving Inhabited, DecidableEq

namespace Tree

open PatriciaKey

variable {K α : Type} [PatriciaKey K]

/-- A branch over two non-empty trees with prefixes `p0` and `p1` that differ
on a bit both prefixes cover; Sparta's `join_trees`. -/
def join (p0 : K) (t0 : Tree K α) (p1 : K) (t1 : Tree K α) : Tree K α :=
  let m := lowBit (p0 ^^^ p1)
  if p0 &&& m = 0 then .br (p0 &&& (m - 1)) m t0 t1
  else .br (p0 &&& (m - 1)) m t1 t0

/-- A branch, or the other child when one child is empty; Sparta's
`make_branch`. -/
def mkBr (p m : K) : Tree K α → Tree K α → Tree K α
  | .nil, r => r
  | l, .nil => l
  | l, r => .br p m l r

/-- The value of a key; Sparta's `find_value_by_key`. -/
def find? : Tree K α → K → Option α
  | .nil, _ => none
  | .leaf k' v, k => if k = k' then some v else none
  | .br _ m l r, k => if k &&& m = 0 then find? l k else find? r k

/-- Whether the tree holds `k`; Sparta's `contains`. -/
def contains (t : Tree K α) (k : K) : Bool := (t.find? k).isSome

/-- The tree holding at most `k`: empty for `none`, a leaf for a value. -/
def ofOpt (k : K) : Option α → Tree K α
  | none => .nil
  | some v => .leaf k v

/-- `t` and a new leaf for `k`, a key `t` does not hold, if `g none` gives
`k` a value; else `t` itself. `p` is the key or prefix of `t`. This is
Sparta's `make_new_leaf` followed by `join_trees`. -/
def joinNewLeaf (g : Option α → Option α) (k p : K) (t : Tree K α) : Tree K α :=
  match g none with
  | none => t
  | some w => join k (.leaf k w) p t

/-- Replaces the value at `k` by `g` of the old one (`none` = absent);
Sparta's `update_leaf_by_key`. -/
def alter (g : Option α → Option α) (k : K) : Tree K α → Tree K α
  | .nil => ofOpt k (g none)
  | .leaf k' v =>
    if k = k' then ofOpt k (g (some v))
    else joinNewLeaf g k k' (.leaf k' v)
  | .br p m l r =>
    if k &&& (m - 1) = p then
      if k &&& m = 0 then mkBr p m (alter g k l) r
      else mkBr p m l (alter g k r)
    else joinNewLeaf g k p (.br p m l r)

/-- Binds `k` to `v`; Sparta's `upsert_leaf_by_key`. -/
def insert (k : K) (v : α) (t : Tree K α) : Tree K α := alter (fun _ => some v) k t

/-- Removes `k`; Sparta's `remove_leaf_by_key`. -/
def erase (k : K) (t : Tree K α) : Tree K α := alter (fun _ => none) k t

/-- The value of a key in a union: the combination when both maps hold it,
else the one value there is. -/
def unionOpt (f : α → α → Option α) : Option α → Option α → Option α
  | none, y => y
  | x, none => x
  | some a, some b => f a b

/-- The value of a key in an intersection. -/
def interOpt (f : α → α → Option α) : Option α → Option α → Option α
  | some a, some b => f a b
  | _, _ => none

/-- The value of a key in a difference. -/
def diffOpt (f : α → α → Option α) : Option α → Option α → Option α
  | some a, none => some a
  | some a, some b => f a b
  | none, _ => none

/-- `union f s t` at key `k` is `f (s k) (t k)` when both hold `k`
(`f` gets the left operand's value first); Sparta's `merge_trees`. -/
def union (f : α → α → Option α) : Tree K α → Tree K α → Tree K α
  | .nil, t => t
  | s, .nil => s
  | s, .leaf k b => alter (fun o => unionOpt f o (some b)) k s
  | .leaf k a, t => alter (fun o => unionOpt f (some a) o) k t
  | .br p m s0 s1, .br q n t0 t1 =>
    if m = n ∧ p = q then
      mkBr p m (union f s0 t0) (union f s1 t1)
    else if m < n ∧ q &&& (m - 1) = p then
      if q &&& m = 0 then mkBr p m (union f s0 (.br q n t0 t1)) s1
      else mkBr p m s0 (union f s1 (.br q n t0 t1))
    else if n < m ∧ p &&& (n - 1) = q then
      if p &&& n = 0 then mkBr q n (union f (.br p m s0 s1) t0) t1
      else mkBr q n t0 (union f (.br p m s0 s1) t1)
    else join p (.br p m s0 s1) q (.br q n t0 t1)

/-- `inter f s t` at key `k` is `f (s k) (t k)` when both hold `k` (`f`
gets the left operand's value first), and holds no key only one operand
holds; Sparta's `intersect_trees`. -/
def inter (f : α → α → Option α) : Tree K α → Tree K α → Tree K α
  | .nil, _ => .nil
  | _, .nil => .nil
  | .leaf k a, t => ofOpt k (interOpt f (some a) (find? t k))
  | s, .leaf k b => ofOpt k (interOpt f (find? s k) (some b))
  | .br p m s0 s1, .br q n t0 t1 =>
    if m = n ∧ p = q then
      mkBr p m (inter f s0 t0) (inter f s1 t1)
    else if m < n ∧ q &&& (m - 1) = p then
      if q &&& m = 0 then inter f s0 (.br q n t0 t1)
      else inter f s1 (.br q n t0 t1)
    else if n < m ∧ p &&& (n - 1) = q then
      if p &&& n = 0 then inter f (.br p m s0 s1) t0
      else inter f (.br p m s0 s1) t1
    else .nil

/-- `diff f s t` at key `k` is `f (s k) (t k)` when both hold `k` (`f`
gets the left operand's value first), keeps the keys only `s` holds, and
holds no key only `t` holds; Sparta's `diff_trees`. -/
def diff (f : α → α → Option α) : Tree K α → Tree K α → Tree K α
  | .nil, _ => .nil
  | s, .nil => s
  | .leaf k a, t => ofOpt k (diffOpt f (some a) (find? t k))
  | s, .leaf k b => alter (fun o => diffOpt f o (some b)) k s
  | .br p m s0 s1, .br q n t0 t1 =>
    if m = n ∧ p = q then
      mkBr p m (diff f s0 t0) (diff f s1 t1)
    else if m < n ∧ q &&& (m - 1) = p then
      if q &&& m = 0 then mkBr p m (diff f s0 (.br q n t0 t1)) s1
      else mkBr p m s0 (diff f s1 (.br q n t0 t1))
    else if n < m ∧ p &&& (n - 1) = q then
      if p &&& n = 0 then diff f (.br p m s0 s1) t0
      else diff f (.br p m s0 s1) t1
    else .br p m s0 s1

/-- What a key that a tree does not hold stands for in `leq`: the bottom or
the top of the value order; Sparta's `default_value_kind`. -/
inductive DefaultKind where
  | bottom
  | top
  deriving DecidableEq, Repr

/-- Pointwise order, with a key that a tree does not hold standing for the
bottom or the top of the value order `le`, as `kind` says; Sparta's
`is_tree_leq`. -/
def leq (le : α → α → Bool) (kind : DefaultKind) : Tree K α → Tree K α → Bool
  | .nil, .nil => true
  | .nil, _ => kind == .bottom
  | _, .nil => kind == .top
  | .leaf k a, .leaf k' b => k == k' && le a b
  | .leaf k a, t =>
    match kind with
    | .top => false
    | .bottom =>
      match find? t k with
      | none => false
      | some b => le a b
  | s, .leaf k b =>
    match kind with
    | .bottom => false
    | .top =>
      match find? s k with
      | none => false
      | some a => le a b
  | .br p m s0 s1, .br q n t0 t1 =>
    if m = n ∧ p = q then leq le kind s0 t0 && leq le kind s1 t1
    else if m < n ∧ q &&& (m - 1) = p then
      kind == .top && (if q &&& m = 0 then leq le kind s0 (.br q n t0 t1)
                       else leq le kind s1 (.br q n t0 t1))
    else if n < m ∧ p &&& (n - 1) = q then
      kind == .bottom && (if p &&& n = 0 then leq le kind (.br p m s0 s1) t0
                          else leq le kind (.br p m s0 s1) t1)
    else false

/-- Every key of `s` is a key of `t`; Sparta's `is_subset_of`. This is `leq`
with a missing key as the bottom and every value below every other. -/
def subset (s t : Tree K α) : Bool := leq (fun _ _ => true) .bottom s t

/-- Structural equality; Sparta's `is_tree_equal`. -/
def equal (eq : α → α → Bool) : Tree K α → Tree K α → Bool
  | .nil, .nil => true
  | .leaf k a, .leaf k' b => k == k' && eq a b
  | .br p m l r, .br p' m' l' r' =>
    p == p' && m == m' && equal eq l l' && equal eq r r'
  | _, _ => false

/-- Keeps the bindings `pred` accepts; Sparta's `filter_tree`. -/
def filter (pred : K → α → Bool) : Tree K α → Tree K α
  | .nil => .nil
  | .leaf k v => if pred k v then .leaf k v else .nil
  | .br p m l r => mkBr p m (filter pred l) (filter pred r)

/-- Replaces every value `v` by `g v`, dropping the key when `g v` is the
default; Sparta's `update_all_leafs` (`transform` of a map). -/
def transform (g : α → Option α) : Tree K α → Tree K α
  | .nil => .nil
  | .leaf k v => ofOpt k (g v)
  | .br p m l r => mkBr p m (transform g l) (transform g r)

/-- Removes every key that shares a bit with `keyMask`; Sparta's
`erase_keys_matching`. A branch whose prefix shares a bit with the mask
holds only such keys. Otherwise, a branch on a bit above every bit of the
mask holds none. -/
def eraseMatching (keyMask : K) : Tree K α → Tree K α
  | .nil => .nil
  | .leaf k v => if keyMask &&& k = 0 then .leaf k v else .nil
  | .br p m l r =>
    if keyMask &&& p ≠ 0 then .nil
    else if keyMask < m then .br p m l r
    else mkBr p m (eraseMatching keyMask l) (eraseMatching keyMask r)

/-- The bindings in Sparta's iteration order: the left subtree first. -/
def toList : Tree K α → List (K × α)
  | .nil => []
  | .leaf k v => [(k, v)]
  | .br _ _ l r => toList l ++ toList r

/-- Sparta's `visit_all_leafs`, as a fold in iteration order. -/
def fold {β : Type} (f : β → K → α → β) (init : β) : Tree K α → β
  | .nil => init
  | .leaf k v => f init k v
  | .br _ _ l r => fold f (fold f init l) r

/-- The number of keys. -/
def size : Tree K α → Nat
  | .nil => 0
  | .leaf _ _ => 1
  | .br _ _ l r => size l + size r

/-- Whether some binding satisfies `pred`. -/
def any (pred : K → α → Bool) : Tree K α → Bool
  | .nil => false
  | .leaf k v => pred k v
  | .br _ _ l r => any pred l || any pred r

/-- The key of a tree that is a single leaf; Sparta's `as_leaf_key`. A
well-formed tree with one key is a leaf. -/
def leafKey? : Tree K α → Option K
  | .leaf k _ => some k
  | _ => none

end Tree

end LeanSparta
