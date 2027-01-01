/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Signed bounds

`sparta::IntervalDomain<Num>` stores its two bounds in the integer type
`Num`; this model covers signed `Num` of a fixed width. A bound here is a
`BitVec n`, read as a signed integer with `BitVec.toInt`; `n` is the width
of `Num`. Facts about `MIN`
need `[NeZero n]`, which the header's `static_assert(MIN < MAX)` gives.
`MIN` is `BitVec.intMin n` and `MAX` is `BitVec.intMax n`.

Every order comparison is signed (`BitVec.slt`, `BitVec.sle`), and equality
compares the stored bits. Core Lean's `<`, `≤`, `min` and `max` on `BitVec`
compare unsigned and appear nowhere in the interval model.

The facts below add, to core Lean's, the range endpoints, the tests against
`MIN` and `MAX`, and sums and differences that do not overflow. The later
proofs convert bounds to integers once and finish with `omega`, which treats
`2 ^ (n - 1)` as an unknown positive number (`two_pow_pos`).
-/

namespace LeanSparta.Interval

open BitVec

variable {n : Nat}

/-! ## The range of a bound -/

theorem two_pow_pos : (0 : Int) < 2 ^ (n - 1) := Int.pow_pos (by decide)

theorem toInt_le_two_pow_sub_one (a : BitVec n) : a.toInt ≤ 2 ^ (n - 1) - 1 := by
  have := toInt_lt (x := a)
  omega

/-- `MIN` is `-2^(n-1)`. -/
theorem toInt_intMin' [NeZero n] : (intMin n).toInt = -2 ^ (n - 1) :=
  toInt_intMin_of_pos (Nat.pos_of_neZero n)

theorem eq_intMin_iff_toInt [NeZero n] {a : BitVec n} : a = intMin n ↔ a.toInt = -2 ^ (n - 1) := by
  rw [← toInt_inj, toInt_intMin']

theorem eq_intMax_iff_toInt {a : BitVec n} : a = intMax n ↔ a.toInt = 2 ^ (n - 1) - 1 := by
  rw [← toInt_inj, toInt_intMax]

/-! ## Arithmetic without overflow -/

/-- A sum that fits in `Num` is the integer sum. -/
theorem toInt_add_of_range {a b : BitVec n} (lo : -2 ^ (n - 1) ≤ a.toInt + b.toInt)
    (hi : a.toInt + b.toInt ≤ 2 ^ (n - 1) - 1) : (a + b).toInt = a.toInt + b.toInt := by
  apply toInt_add_of_not_saddOverflow
  simp only [saddOverflow, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- A difference that fits in `Num` is the integer difference. -/
theorem toInt_sub_of_range {a b : BitVec n} (lo : -2 ^ (n - 1) ≤ a.toInt - b.toInt)
    (hi : a.toInt - b.toInt ≤ 2 ^ (n - 1) - 1) : (a - b).toInt = a.toInt - b.toInt := by
  apply toInt_sub_of_not_ssubOverflow
  simp only [ssubOverflow, Bool.or_eq_true, decide_eq_true_eq]
  omega

end LeanSparta.Interval
