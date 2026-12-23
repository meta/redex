/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Bit-vector facts behind the Patricia trees

Everything here holds for bit vectors of any width, so one proof covers
32-bit and 64-bit keys. The proofs reason bit by bit with `getLsbD` and use
no SAT solver, so they rely only on Lean's standard axioms.

Three facts carry the trees:
- `twoPow w i - 1` has exactly the bits below `i` (`getLsbD_twoPow_sub_one`);
- `x &&& (~~~x + 1)` is the lowest set bit of `x` (`lowBit_eq_twoPow`);
- powers of two compare like their exponents (`twoPow_lt_twoPow_iff`).
-/

namespace LeanSparta.Bits

open BitVec

variable {w : Nat}

/-- A bit vector is zero exactly when it has no set bit. -/
theorem eq_zero_iff {x : BitVec w} : x = 0#w ↔ ∀ j, x.getLsbD j = false := by
  constructor
  · intro h j; simp [h]
  · intro h; exact eq_of_getLsbD_eq fun j _ => by simp [h j]

theorem ne_zero_iff {x : BitVec w} : x ≠ 0#w ↔ ∃ j, x.getLsbD j = true := by
  rw [Ne, eq_zero_iff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h fun j => by
      cases hj : x.getLsbD j
      · rfl
      · exact absurd ⟨j, hj⟩ hn
  · rintro ⟨j, hj⟩ h
    rw [h j] at hj
    cases hj

/-- Some bit of `x` is set, and `t` is the lowest one. -/
structure LowestBit (x : BitVec w) (t : Nat) : Prop where
  lt : t < w
  set : x.getLsbD t = true
  below : ∀ j, j < t → x.getLsbD j = false

theorem exists_least {P : Nat → Prop} (n : Nat) (h : P n) :
    ∃ t, P t ∧ ∀ j, j < t → ¬ P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hj : ∃ j, j < n ∧ P j
    · obtain ⟨j, hjn, hPj⟩ := hj
      exact ih j hjn hPj
    · exact ⟨n, h, fun j hjn hPj => hj ⟨j, hjn, hPj⟩⟩

theorem exists_lowestBit {x : BitVec w} (hx : x ≠ 0#w) : ∃ t, LowestBit x t := by
  obtain ⟨j, hj⟩ := ne_zero_iff.mp hx
  obtain ⟨t, ht, hmin⟩ := exists_least (P := fun j => x.getLsbD j = true) j hj
  refine ⟨t, ⟨?_, ht, fun i hi => ?_⟩⟩
  · apply Classical.byContradiction
    intro hlt
    rw [getLsbD_of_ge x t (by omega)] at ht
    cases ht
  · cases hxi : x.getLsbD i
    · rfl
    · exact absurd hxi (hmin i hi)

/-! ## Masks below a bit -/

/-- `twoPow w i - 1` is the mask of the bits below `i`. -/
theorem getLsbD_twoPow_sub_one {i : Nat} (hi : i < w) (j : Nat) :
    (twoPow w i - 1#w).getLsbD j = decide (j < i) := by
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hlt : 2 ^ i < 2 ^ w := (Nat.pow_lt_pow_iff_right (by decide)).mpr hi
  have h1 : 1 < 2 ^ w := by
    have : 2 ^ 0 < 2 ^ w := (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
    simpa using this
  have hval : (twoPow w i - 1#w).toNat = 2 ^ i - 1 := by
    rw [toNat_sub, toNat_twoPow_of_lt hi, toNat_ofNat, Nat.mod_eq_of_lt h1]
    have : 2 ^ w - 1 + 2 ^ i = (2 ^ i - 1) + 2 ^ w := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [← testBit_toNat, hval, Nat.testBit_two_pow_sub_one]

theorem twoPow_lt_twoPow_iff {i j : Nat} (hi : i < w) (hj : j < w) :
    twoPow w i < twoPow w j ↔ i < j := by
  rw [lt_def, toNat_twoPow_of_lt hi, toNat_twoPow_of_lt hj]
  exact Nat.pow_lt_pow_iff_right (by decide)

/-! ## The lowest set bit -/

/-- `x &&& (~~~x + 1)` (Sparta's `get_lowest_bit`) is the lowest set bit
of a non-zero `x`. -/
theorem lowBit_eq_twoPow {x : BitVec w} {t : Nat} (h : LowestBit x t) :
    x &&& (~~~x + 1#w) = twoPow w t := by
  rw [← neg_eq_not_add]
  apply eq_of_getLsbD_eq
  intro j hj
  simp only [getLsbD_and, getLsbD_neg, getLsbD_twoPow, hj, h.lt, decide_true, Bool.true_and]
  by_cases hjt : j = t
  · subst hjt
    have : ¬ ∃ i, i < j ∧ x.getLsbD i = true := fun ⟨i, hi, hx⟩ => by
      rw [h.below i hi] at hx; cases hx
    simp [h.set, this]
  · rcases Nat.lt_or_gt_of_ne hjt with hlt | hgt
    · simp [h.below j hlt, Ne.symm hjt]
    · have : ∃ i, i < j ∧ x.getLsbD i = true := ⟨t, hgt, h.set⟩
      cases hx : x.getLsbD j <;> simp [this, Ne.symm hjt]

end LeanSparta.Bits
