/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
/-!
# What Sparta's combining functions must satisfy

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

end LeanSparta
