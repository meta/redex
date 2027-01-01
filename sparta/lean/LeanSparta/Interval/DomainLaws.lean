/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Interval.Lattice

/-!
# The abstract-domain laws of intervals

Sparta's `AbstractDomain` (`xplat/sparta/include/sparta/AbstractDomain.h`)
states part of its contract in comments: `leq` is a partial order, `equals`
agrees with `leq` in both directions, and, if the domain is a lattice, join
and meet are the least upper bound and the greatest lower bound.
`Basic.lean` and `Lattice.lean` prove those for intervals, the order in
the first and the operations in the second. This file adds the routine laws
a caller needs when it treats intervals as an abstract domain, under names
that say which law each theorem is. The order laws — `bottom_leq`,
`leq_top`, `bottom_ne_top`, `leq_refl`, `leq_trans` and `leq_antisymm` —
are already in `Basic.lean`, so what's left is:

- join and meet: `join_self`, `meet_self`, bottom as the identity of join,
  top as the identity of meet, and bottom absorbing meet;
- widening has join's idempotence and bottom identity, and narrowing has
  meet's idempotence, top identity and bottom absorption;
- the meaning: `gamma_meet` (with `gamma_mono`, `gamma_top` and
  `gamma_bottom` from the other files).

The join and meet identities follow from the order laws. Widening and
narrowing need their definitions or their bound theorems, because the order
laws alone do not determine them.
-/

namespace LeanSparta.Interval

variable {n : Nat} [NeZero n]

/-! ## Join -/

@[simp] theorem join_self (a : Interval n) : join a a = a :=
  leq_antisymm (join_least (leq_refl a) (leq_refl a)) (leq_join_left a a)

@[simp] theorem join_bottom_left (a : Interval n) : join bottom a = a :=
  leq_antisymm (join_least (bottom_leq a) (leq_refl a)) (leq_join_right bottom a)

@[simp] theorem join_bottom_right (a : Interval n) : join a bottom = a :=
  leq_antisymm (join_least (leq_refl a) (bottom_leq a)) (leq_join_left a bottom)

/-! ## Meet -/

/-- Meet keeps every integer both arguments hold: the direction of
`gamma_meet_iff` that says meet keeps common integers. -/
theorem gamma_meet (a b : Interval n) (x : Int) (ha : gamma a x) (hb : gamma b x) :
    gamma (meet a b) x :=
  (gamma_meet_iff a b x).mpr ⟨ha, hb⟩

@[simp] theorem meet_self (a : Interval n) : meet a a = a :=
  leq_antisymm (meet_leq_left a a) (meet_greatest (leq_refl a) (leq_refl a))

@[simp] theorem meet_top_left (a : Interval n) : meet top a = a :=
  leq_antisymm (meet_leq_right top a) (meet_greatest (leq_top a) (leq_refl a))

@[simp] theorem meet_top_right (a : Interval n) : meet a top = a :=
  leq_antisymm (meet_leq_left a top) (meet_greatest (leq_refl a) (leq_top a))

@[simp] theorem meet_bottom_left (a : Interval n) : meet bottom a = bottom :=
  leq_antisymm (meet_leq_left bottom a) (bottom_leq _)

@[simp] theorem meet_bottom_right (a : Interval n) : meet a bottom = bottom :=
  leq_antisymm (meet_leq_right a bottom) (bottom_leq _)

/-! ## Widening -/

/-- Widening bottom copies the right argument, here bottom itself; otherwise
neither bound of `a` is beyond itself, so widening keeps both. -/
@[simp] theorem widen_self (a : Interval n) : widen a a = a := by
  apply Subtype.ext
  cases ha : a.val.isBottom <;> simp [widen, Raw.widen, ha, BitVec.slt_iff_toInt_lt]

@[simp] theorem widen_bottom_left (a : Interval n) : widen bottom a = a :=
  Subtype.ext (Raw.widen_of_isBottom a.val Raw.isBottom_bottom)

@[simp] theorem widen_bottom_right (a : Interval n) : widen a bottom = a := by
  cases ha : a.isBottom
  · apply Subtype.ext
    rw [Raw.ext_iff_toInt]
    have := Raw.widen_cases Raw.bottom ha
    have := Raw.bottom_toInt (n := n)
    have := a.val.bounds
    simp only [widen, bottom]
    omega
  · rw [(isBottom_iff a).mp ha]
    exact widen_bottom_left bottom

/-! ## Narrowing -/

@[simp] theorem narrow_self (a : Interval n) : narrow a a = a :=
  leq_antisymm (narrow_leq_left a a) (leq_narrow_of_leq (leq_refl a))

@[simp] theorem narrow_bottom_left (a : Interval n) : narrow bottom a = bottom :=
  leq_antisymm (narrow_leq_left bottom a) (bottom_leq _)

@[simp] theorem narrow_bottom_right (a : Interval n) : narrow a bottom = bottom :=
  Subtype.ext (Raw.narrow_of_isBottom a.val Raw.isBottom_bottom)

/-- Both bounds of top are infinite, so narrowing top by a non-bottom `a`
takes both bounds of `a`. -/
@[simp] theorem narrow_top_left (a : Interval n) : narrow top a = a := by
  cases ha : a.isBottom
  · apply Subtype.ext
    have ha : a.val.isBottom = false := ha
    simp [narrow, Raw.narrow, Raw.normalize, top, Raw.top, ha]
  · rw [(isBottom_iff a).mp ha]
    exact narrow_bottom_right top

@[simp] theorem narrow_top_right (a : Interval n) : narrow a top = a :=
  leq_antisymm (narrow_leq_left a top) (by
    simpa only [meet_top_right] using meet_leq_narrow a top)

end LeanSparta.Interval
