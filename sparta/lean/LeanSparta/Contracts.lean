/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Tree

/-!
# What Sparta's maps need of their values and combining functions

`PatriciaTreeMap.h` states these conditions on the combining function `f`
of `union_with`, `intersection_with` and `difference_with`, with `d` the
map's default value. The map operations in `LeanSparta.Map` take, as proof
arguments, the conditions it states for each, including the last one, which
only the C++ needs:

- `Idempotent f` (`f x x = x`), for union and intersection: a subtree both
  operands share is kept without calling `f` on its values;
- `DefaultIsIdentity d f` (`f d x = x` and `f x d = x`), for union: a
  binding that only one map holds is usually kept without a call, but goes
  through `f` with `d` when the merge inserts it, as a single leaf, into the
  other map's subtree;
- `SelfDiffIsDefault d f` (`f x x = d`), for difference: a subtree both
  operands share is removed without calling `f`;
- `DefaultAbsorbs d f` (`f d x = d`), for difference: a binding that only
  the right map holds goes through `f` with `d` when the right side is a
  single leaf and the left side is a branch.

`leq` of two maps needs more of the values: an order on them and whether
the default is its top or its bottom, so that a missing key compares as
the default does. Sparta takes both from the map's value interface, a
template parameter (`AbstractMapValue.h`: `leq` and `default_value_kind`).
`ValueInterface` is that part of it, with the law that ties the two
together; the map's type carries the default, and `[BEq α]` the
equality.
-/

namespace LeanSparta

/-- `f x x = x`. -/
def Idempotent {α : Type} (f : α → α → α) : Prop := ∀ x, f x x = x

/-- The default `d` is the identity of `f` on both sides. -/
def DefaultIsIdentity {α : Type} (d : α) (f : α → α → α) : Prop :=
  ∀ x, f d x = x ∧ f x d = x

/-- `f x x` is the default `d`. -/
def SelfDiffIsDefault {α : Type} (d : α) (f : α → α → α) : Prop := ∀ x, f x x = d

/-- `f d x` is the default `d`: the default absorbs from the left. -/
def DefaultAbsorbs {α : Type} (d : α) (f : α → α → α) : Prop := ∀ x, f d x = d

/-- The value order of a map with default `d`, and whether `d` is its top or
its bottom. `extremal` says that the kind is right: when `d` is the top,
every other value is below `d` and `d` is below no other value; when `d`
is the bottom, the other way around. -/
structure ValueInterface (α : Type) (d : α) where
  /-- Whether `d` is the bottom or the top of `leq`. -/
  defaultKind : Tree.DefaultKind
  /-- The order on the values. -/
  leq : α → α → Bool
  leq_refl : ∀ (x : α), leq x x = true
  extremal : ∀ (x : α), x ≠ d →
    leq x d = (defaultKind == .top) ∧ leq d x = (defaultKind == .bottom)

end LeanSparta
