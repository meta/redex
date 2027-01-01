/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Interval.Bounds

/-!
# Sparta's `IntervalDomain`: representation, meaning and order

A model of `sparta::IntervalDomain<Num>`
(`xplat/sparta/include/sparta/IntervalDomain.h`) for a signed `Num` of `n`
bits, `n > 0`, in two layers, as LeanSparta's trees have them:

- `Raw n` is the pair of fields the C++ stores, `m_lb` and `m_ub`. Addition
  and the lattice operations are written on `Raw` as the header writes
  them: the same comparisons and checks, in the same order, with the
  assignments to the two separate fields written as one pair.
- `Interval n` is the subtype of the `Raw` values the C++ can reach through
  its public interface (`Raw.WF`): bounds in order, or bottom in its one
  encoding `{MAX, MIN}`. Every such value is a constructor's result
  (`eq_constructor`), and each operation that returns an interval is lifted
  to it with the proof that it keeps `WF`. Lean's `=` on `Interval n`
  compares the two fields, as the C++ `equals` does (`equals_iff`); `WF`
  makes it also mean equal sets of integers (`gamma_injective`).

The header gives the extreme values of `Num` a second meaning. In a
non-bottom interval, a lower bound of `MIN` means -infinity and an upper
bound of `MAX` means +infinity, while a lower bound of `MAX` and an upper
bound of `MIN` are ordinary. So `{MAX, MAX}` (`high()`) holds every integer
from `MAX` up, and `{MIN, MIN}` (`low()`) every integer up to `MIN`.
`gamma a x` says which integers `a` describes; `Num` is only where the
bounds are stored, so `x` is any integer. Values of `Num` are `BitVec n`
here; a C++ argument of a wider type converts to `Num` before the call.

The intervals then have the structure the textbooks ask of an abstract
domain, before any operation on them. `leq` is inclusion of the integers
described and a partial order, with bottom least, top greatest, and one
interval for each set of integers that occurs. And every set of integers
has a best interval, `alpha S`: the smallest interval holding `S`, so
`alpha` and `gamma` form a Galois connection (`alpha_leq_iff`).
`gamma` and `alpha` are mathematics about the model, not C++ operations.

Only signed `Num` is modeled, which is all the C++ accepts: its
`static_assert` rejects unsigned types and `bool`.

The base class's `operator==` and `operator!=` call `equals`; they are Lean's
`==` and `!=` on intervals (`beq_eq_equals`, `bne_eq_not_equals`).
`Lattice.lean` models the lattice operations; its functional operations
also give the results of the base class's copying `join`, `meet`,
`widening` and `narrowing`.

Not modeled: `hash` and `operator<<`; `set_to_bottom()` and `set_to_top()`,
which store `bottom()` and `top()`; the exceptions the runtime checks throw;
and mutation, since every operation here returns its result.
-/

namespace LeanSparta.Interval

open BitVec

/-- The two fields of an `IntervalDomain<Num>`, `m_lb` and `m_ub`. -/
@[ext]
structure Raw (n : Nat) where
  lb : BitVec n
  ub : BitVec n
  deriving DecidableEq, Repr

namespace Raw

variable {n : Nat}

/-- `bottom()`: the encoding `{MAX, MIN}`. -/
def bottom : Raw n := ⟨intMax n, intMin n⟩

/-- `top()`: `{MIN, MAX}`. -/
def top : Raw n := ⟨intMin n, intMax n⟩

/-- `is_bottom()`: `m_lb > m_ub`. -/
def isBottom (a : Raw n) : Bool := a.ub.slt a.lb

/-- `is_top()`: `m_lb == MIN && m_ub == MAX`. -/
def isTop (a : Raw n) : Bool := a.lb == intMin n && a.ub == intMax n

/-- `leq(that)`: `is_bottom() || (that.m_lb <= m_lb && m_ub <= that.m_ub)`. -/
def leq (a b : Raw n) : Bool := a.isBottom || (b.lb.sle a.lb && a.ub.sle b.ub)

/-- `equals(that)`: `m_lb == that.m_lb && m_ub == that.m_ub`. -/
def equals (a b : Raw n) : Bool := a.lb == b.lb && a.ub == b.ub

/-- The values the public interface can produce: bounds in order, or bottom
in its one encoding. For `WF` inputs, `meet_with` and `narrow_with` store
the empty pair they form as `bottom()`, and the other operations give
`bottom()` or ordered bounds. -/
def WF (a : Raw n) : Prop := a.lb.sle a.ub = true ∨ a = bottom

/-- The integers `a` describes: none when `a` is bottom; otherwise every
integer between the bounds, inclusive, where a lower bound of `MIN` is
-infinity and an upper bound of `MAX` is +infinity. -/
def gamma (a : Raw n) (x : Int) : Prop :=
  a.isBottom = false ∧ (a.lb = intMin n ∨ a.lb.toInt ≤ x) ∧ (a.ub = intMax n ∨ x ≤ a.ub.toInt)

/-! ### The same definitions in terms of integers -/

theorem ext_iff_toInt {a b : Raw n} : a = b ↔ a.lb.toInt = b.lb.toInt ∧ a.ub.toInt = b.ub.toInt := by
  rw [toInt_inj, toInt_inj]
  exact Raw.ext_iff

theorem isBottom_iff_toInt {a : Raw n} : a.isBottom = true ↔ a.ub.toInt < a.lb.toInt := slt_iff_toInt_lt

theorem not_isBottom_iff_toInt {a : Raw n} : a.isBottom = false ↔ a.lb.toInt ≤ a.ub.toInt := by
  rw [← Bool.not_eq_true, isBottom_iff_toInt]
  omega

theorem leq_iff_toInt {a b : Raw n} :
    a.leq b = true ↔
      a.ub.toInt < a.lb.toInt ∨ (b.lb.toInt ≤ a.lb.toInt ∧ a.ub.toInt ≤ b.ub.toInt) := by
  rw [leq, Bool.or_eq_true, Bool.and_eq_true, isBottom_iff_toInt, sle_iff_toInt_le,
    sle_iff_toInt_le]

/-- Both bounds of any `Raw` value lie in the range of `Num`. -/
theorem bounds (a : Raw n) :
    -2 ^ (n - 1) ≤ a.lb.toInt ∧ a.lb.toInt ≤ 2 ^ (n - 1) - 1 ∧
      -2 ^ (n - 1) ≤ a.ub.toInt ∧ a.ub.toInt ≤ 2 ^ (n - 1) - 1 :=
  ⟨le_toInt _, toInt_le_two_pow_sub_one _,
    le_toInt _, toInt_le_two_pow_sub_one _⟩

theorem WF_bottom : (bottom : Raw n).WF := Or.inr rfl

theorem WF_of_toInt_le {a : Raw n} (h : a.lb.toInt ≤ a.ub.toInt) : a.WF := Or.inl (sle_iff_toInt_le.mpr h)

theorem WF_mk_self (k : BitVec n) : (⟨k, k⟩ : Raw n).WF := WF_of_toInt_le (Int.le_refl _)

theorem WF_mk_intMax (lb : BitVec n) : (⟨lb, intMax n⟩ : Raw n).WF := by
  apply WF_of_toInt_le
  rw [toInt_intMax]
  exact toInt_le_two_pow_sub_one lb

theorem WF_top : (top : Raw n).WF := WF_mk_intMax _

variable [NeZero n]

theorem bottom_toInt :
    (bottom : Raw n).lb.toInt = 2 ^ (n - 1) - 1 ∧ (bottom : Raw n).ub.toInt = -2 ^ (n - 1) :=
  ⟨toInt_intMax, toInt_intMin'⟩

theorem eq_bottom_iff_toInt {a : Raw n} :
    a = bottom ↔ a.lb.toInt = 2 ^ (n - 1) - 1 ∧ a.ub.toInt = -2 ^ (n - 1) := by
  rw [ext_iff_toInt, bottom_toInt.1, bottom_toInt.2]

theorem isBottom_bottom : (bottom : Raw n).isBottom = true := by
  have := two_pow_pos (n := n)
  rw [isBottom_iff_toInt, bottom_toInt.1, bottom_toInt.2]
  omega

theorem WF_intMin_mk (ub : BitVec n) : (⟨intMin n, ub⟩ : Raw n).WF := by
  apply WF_of_toInt_le
  rw [toInt_intMin']
  exact le_toInt ub

theorem WF_iff_toInt {a : Raw n} :
    a.WF ↔ a.lb.toInt ≤ a.ub.toInt ∨ (a.lb.toInt = 2 ^ (n - 1) - 1 ∧ a.ub.toInt = -2 ^ (n - 1)) := by
  rw [WF, sle_iff_toInt_le, eq_bottom_iff_toInt]

theorem gamma_iff_toInt {a : Raw n} {x : Int} :
    a.gamma x ↔ a.lb.toInt ≤ a.ub.toInt ∧
      (a.lb.toInt = -2 ^ (n - 1) ∨ a.lb.toInt ≤ x) ∧ (a.ub.toInt = 2 ^ (n - 1) - 1 ∨ x ≤ a.ub.toInt) := by
  rw [gamma, not_isBottom_iff_toInt, eq_intMin_iff_toInt, eq_intMax_iff_toInt]

/-- A `WF` value is bottom exactly when it is `bottom`. -/
theorem isBottom_iff_eq_bottom {a : Raw n} (h : a.WF) : a.isBottom = true ↔ a = bottom := by
  have := a.bounds
  have := two_pow_pos (n := n)
  rw [WF_iff_toInt] at h
  rw [isBottom_iff_toInt, eq_bottom_iff_toInt]
  omega

end Raw

/-- `IntervalDomain<Num>` for a signed `Num` of `n` bits: the `Raw` values
its public interface can produce. Lean's `=` on it compares both fields, as
the C++ `equals` does, and is decidable (`Subtype`'s `DecidableEq`). -/
abbrev _root_.LeanSparta.Interval (n : Nat) [NeZero n] := {a : Raw n // a.WF}

variable {n : Nat} [NeZero n]

/-! ## Constructors

The C++ factories check their arguments with `SPARTA_RUNTIME_CHECK`; here
those checks are proof arguments, so the model does not represent the
exceptions, their messages or the order of the checks. -/

/-- `bottom()`. -/
def bottom : Interval n := ⟨Raw.bottom, Raw.WF_bottom⟩

/-- `top()`: `[-inf, +inf]`. -/
def top : Interval n := ⟨Raw.top, Raw.WF_top⟩

/-- `finite(lb, ub)`: `[lb, ub]`, for `MIN < lb <= ub < MAX`. -/
def finite (lb ub : BitVec n)
    (h : (intMin n).slt lb = true ∧ lb.sle ub = true ∧ ub.slt (intMax n) = true) : Interval n :=
  ⟨⟨lb, ub⟩, Or.inl h.2.1⟩

/-- `bounded_below(lb)`: `[lb, +inf]`, for `MIN < lb`. -/
def boundedBelow (lb : BitVec n) (_h : (intMin n).slt lb = true) : Interval n :=
  ⟨⟨lb, intMax n⟩, Raw.WF_mk_intMax lb⟩

/-- `bounded_above(ub)`: `[-inf, ub]`, for `ub < MAX`. -/
def boundedAbove (ub : BitVec n) (_h : ub.slt (intMax n) = true) : Interval n :=
  ⟨⟨intMin n, ub⟩, Raw.WF_intMin_mk ub⟩

/-- `high()`: `[MAX, +inf]`, the integers from `MAX` up. -/
def high : Interval n := ⟨⟨intMax n, intMax n⟩, Raw.WF_mk_self _⟩

/-- `low()`: `[-inf, MIN]`, the integers up to `MIN`. -/
def low : Interval n := ⟨⟨intMin n, intMin n⟩, Raw.WF_mk_self _⟩

/-- The default constructor produces top. -/
instance instInhabited : Inhabited (Interval n) := ⟨top⟩

/-! ## Queries -/

/-- `is_bottom()`. -/
def isBottom (a : Interval n) : Bool := a.val.isBottom

/-- `is_top()`. -/
def isTop (a : Interval n) : Bool := a.val.isTop

/-- `leq(that)`. -/
def leq (a b : Interval n) : Bool := a.val.leq b.val

/-- `equals(that)`. -/
def equals (a b : Interval n) : Bool := a.val.equals b.val

/-- `lower_bound()`: the stored lower bound. The C++ throws on bottom; here
the call needs a proof that `a` is not bottom. -/
def lowerBound (a : Interval n) (_h : a.isBottom = false) : BitVec n := a.val.lb

/-- `upper_bound()`: the stored upper bound. The C++ throws on bottom; here
the call needs a proof that `a` is not bottom. -/
def upperBound (a : Interval n) (_h : a.isBottom = false) : BitVec n := a.val.ub

/-- The integers `a` describes: none for bottom; otherwise every integer
between the bounds, inclusive, where a lower bound of `MIN` is -infinity and
an upper bound of `MAX` is +infinity. -/
def gamma (a : Interval n) (x : Int) : Prop := a.val.gamma x

/-! ## What the constructors describe -/

theorem gamma_finite (lb ub : BitVec n)
    (h : (intMin n).slt lb = true ∧ lb.sle ub = true ∧ ub.slt (intMax n) = true) (x : Int) :
    gamma (finite lb ub h) x ↔ lb.toInt ≤ x ∧ x ≤ ub.toInt := by
  have hlb := slt_iff_toInt_lt.mp h.1
  have hlbub := sle_iff_toInt_le.mp h.2.1
  have hub := slt_iff_toInt_lt.mp h.2.2
  simp only [gamma, finite, Raw.gamma_iff_toInt]
  rw [toInt_intMin'] at hlb
  rw [toInt_intMax] at hub
  omega

theorem gamma_boundedBelow (lb : BitVec n) (h : (intMin n).slt lb = true) (x : Int) :
    gamma (boundedBelow lb h) x ↔ lb.toInt ≤ x := by
  have hlb := slt_iff_toInt_lt.mp h
  have := toInt_le_two_pow_sub_one lb
  simp only [gamma, boundedBelow]
  rw [Raw.gamma_iff_toInt]
  dsimp only
  rw [toInt_intMax]
  rw [toInt_intMin'] at hlb
  omega

theorem gamma_boundedAbove (ub : BitVec n) (h : ub.slt (intMax n) = true) (x : Int) :
    gamma (boundedAbove ub h) x ↔ x ≤ ub.toInt := by
  have hub := slt_iff_toInt_lt.mp h
  have := le_toInt ub
  simp only [gamma, boundedAbove]
  rw [Raw.gamma_iff_toInt]
  dsimp only
  rw [toInt_intMin']
  rw [toInt_intMax] at hub
  omega

theorem gamma_top (x : Int) : gamma (top : Interval n) x := by
  have := two_pow_pos (n := n)
  simp only [gamma, top, Raw.top]
  rw [Raw.gamma_iff_toInt, toInt_intMin', toInt_intMax]
  omega

theorem gamma_bottom (x : Int) : ¬gamma (bottom : Interval n) x := by
  have := two_pow_pos (n := n)
  simp only [gamma, bottom, Raw.gamma_iff_toInt, Raw.bottom_toInt]
  omega

theorem gamma_high (x : Int) : gamma (high : Interval n) x ↔ (intMax n).toInt ≤ x := by
  have := two_pow_pos (n := n)
  simp only [gamma, high]
  rw [Raw.gamma_iff_toInt, toInt_intMax]
  omega

theorem gamma_low (x : Int) : gamma (low : Interval n) x ↔ x ≤ (intMin n).toInt := by
  have := two_pow_pos (n := n)
  simp only [gamma, low]
  rw [Raw.gamma_iff_toInt, toInt_intMin']
  omega

theorem default_eq_top : (default : Interval n) = top := rfl

/-! ## Bottom and top -/

/-- An interval describes some integer exactly when it is not bottom. -/
theorem gamma_nonempty_iff (a : Interval n) : (∃ x, gamma a x) ↔ a.isBottom = false := by
  simp only [gamma, isBottom, Raw.gamma_iff_toInt, Raw.not_isBottom_iff_toInt]
  constructor
  · rintro ⟨x, hx⟩
    omega
  · intro h
    exact ⟨a.val.ub.toInt, by omega⟩

theorem isBottom_iff (a : Interval n) : a.isBottom = true ↔ a = bottom := by
  rw [isBottom, Raw.isBottom_iff_eq_bottom a.property]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    rw [h]
    rfl

theorem isTop_iff (a : Interval n) : a.isTop = true ↔ a = top := by
  rw [isTop, Raw.isTop, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    exact Subtype.ext (Raw.ext h.1 h.2)
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

/-- `upper_bound()` is at least `lower_bound()`, as the header promises. -/
theorem lowerBound_sle_upperBound (a : Interval n) (h : a.isBottom = false) :
    (a.lowerBound h).sle (a.upperBound h) = true := by
  rw [sle_iff_toInt_le]
  exact Raw.not_isBottom_iff_toInt.mp h

/-! ## The bounds and the integers between them -/

/-- A non-bottom interval holds an integer exactly when the integer
respects `lower_bound()` and `upper_bound()`, where a lower bound of `MIN`
and an upper bound of `MAX` impose no limit. -/
theorem gamma_iff_bounds (a : Interval n) (h : a.isBottom = false) (x : Int) :
    gamma a x ↔ (a.lowerBound h = intMin n ∨ (a.lowerBound h).toInt ≤ x) ∧
      (a.upperBound h = intMax n ∨ x ≤ (a.upperBound h).toInt) := by
  have h : a.val.isBottom = false := h
  simp only [gamma, Raw.gamma, lowerBound, upperBound, h, true_and]

/-- The lower bound itself is an integer of a non-bottom interval: the
bounds are inclusive, even where a bound of `MIN` also means -infinity. -/
theorem gamma_lowerBound (a : Interval n) (h : a.isBottom = false) :
    gamma a (a.lowerBound h).toInt := by
  rw [gamma_iff_bounds a h]
  have := Raw.not_isBottom_iff_toInt.mp h
  simp only [lowerBound, upperBound]
  omega

/-- The upper bound itself is an integer of a non-bottom interval. -/
theorem gamma_upperBound (a : Interval n) (h : a.isBottom = false) :
    gamma a (a.upperBound h).toInt := by
  rw [gamma_iff_bounds a h]
  have := Raw.not_isBottom_iff_toInt.mp h
  simp only [lowerBound, upperBound]
  omega

/-- **An interval has no holes**: it holds every integer between two
integers it holds. No holes is not enough to be an interval, though. The
one-integer set `{MIN}` has none, but an interval holding `MIN` has a
lower bound of `MIN`, which means -infinity, so it holds integers below
`MIN` too; `{MAX}` is the same at the other end. -/
theorem gamma_convex (a : Interval n) {x y z : Int} (hx : gamma a x) (hz : gamma a z)
    (hxy : x ≤ y) (hyz : y ≤ z) : gamma a y := by
  simp only [gamma, Raw.gamma_iff_toInt] at hx hz ⊢
  omega

/-! ## The order and equality -/

/-- `leq` on intervals, in terms of integers. -/
theorem leq_iff_toInt {a b : Interval n} :
    leq a b = true ↔ a.val.ub.toInt < a.val.lb.toInt ∨
      (b.val.lb.toInt ≤ a.val.lb.toInt ∧ a.val.ub.toInt ≤ b.val.ub.toInt) :=
  Raw.leq_iff_toInt

/-- **`leq` is inclusion**: `a` is below `b` exactly when every integer of
`a` is an integer of `b`. -/
theorem leq_iff (a b : Interval n) : leq a b = true ↔ ∀ x, gamma a x → gamma b x := by
  simp only [leq_iff_toInt, gamma, Raw.gamma_iff_toInt]
  have := two_pow_pos (n := n)
  have := a.val.bounds
  have := b.val.bounds
  constructor
  · intro h x hx
    omega
  · intro h
    by_cases ha : a.val.ub.toInt < a.val.lb.toInt
    · exact Or.inl ha
    · -- `b` holds both bounds of `a`, and, where a bound of `a` is
      -- infinite, an integer beyond `MIN` or `MAX`.
      have lower := h a.val.lb.toInt (by omega)
      have upper := h a.val.ub.toInt (by omega)
      have belowMin : a.val.lb.toInt = -2 ^ (n - 1) → b.val.lb.toInt = -2 ^ (n - 1) := fun hm => by
        have := h (-2 ^ (n - 1) - 1) (by omega)
        omega
      have aboveMax : a.val.ub.toInt = 2 ^ (n - 1) - 1 → b.val.ub.toInt = 2 ^ (n - 1) - 1 := fun hm => by
        have := h (2 ^ (n - 1)) (by omega)
        omega
      right
      omega

/-- **A larger fact allows more**: what `a` allows, every `b` above it
allows. -/
theorem gamma_mono {a b : Interval n} (h : leq a b = true) (x : Int) (hx : gamma a x) :
    gamma b x :=
  (leq_iff a b).mp h x hx

theorem leq_refl (a : Interval n) : leq a a = true := (leq_iff a a).mpr fun _ hx => hx

theorem leq_trans {a b c : Interval n} (hab : leq a b = true) (hbc : leq b c = true) :
    leq a c = true :=
  (leq_iff a c).mpr fun x hx => gamma_mono hbc x (gamma_mono hab x hx)

theorem leq_antisymm {a b : Interval n} (hab : leq a b = true) (hba : leq b a = true) :
    a = b := by
  have ha := Raw.WF_iff_toInt.mp a.property
  have hb := Raw.WF_iff_toInt.mp b.property
  rw [leq_iff_toInt] at hab hba
  apply Subtype.ext
  rw [Raw.ext_iff_toInt]
  have := a.val.bounds
  have := b.val.bounds
  omega

/-- **An interval is determined by its integers.** -/
theorem gamma_injective {a b : Interval n} (h : ∀ x, gamma a x ↔ gamma b x) : a = b :=
  leq_antisymm ((leq_iff a b).mpr fun x => (h x).mp) ((leq_iff b a).mpr fun x => (h x).mpr)

/-- Bottom is below every interval. -/
theorem bottom_leq (a : Interval n) : leq bottom a = true := by
  simp only [leq, bottom, Raw.leq, Raw.isBottom_bottom, Bool.true_or]

theorem leq_top (a : Interval n) : leq a top = true :=
  (leq_iff a top).mpr fun x _ => gamma_top x

theorem bottom_ne_top : (bottom : Interval n) ≠ top := by
  intro h
  have := gamma_top (n := n) 0
  rw [← h] at this
  exact gamma_bottom 0 this

/-- **`equals` is equality.** -/
theorem equals_iff (a b : Interval n) : equals a b = true ↔ a = b := by
  simp only [equals, Raw.equals, Bool.and_eq_true, beq_iff_eq, Subtype.ext_iff, Raw.ext_iff]

/-- `AbstractDomain.h`'s statement of `equals`: `a.equals(b)` is
`a.leq(b) && b.leq(a)`. -/
theorem equals_iff_leq (a b : Interval n) :
    equals a b = true ↔ leq a b = true ∧ leq b a = true := by
  rw [equals_iff]
  exact ⟨fun h => h ▸ ⟨leq_refl a, leq_refl a⟩, fun h => leq_antisymm h.1 h.2⟩

/-- The base class's `operator==`, which calls `equals`, is Lean's `==`. -/
theorem beq_eq_equals (a b : Interval n) : (a == b) = equals a b := by
  rw [Bool.eq_iff_iff, beq_iff_eq, equals_iff]

/-- The base class's `operator!=`, which negates `equals`, is Lean's `!=`. -/
theorem bne_eq_not_equals (a b : Interval n) : (a != b) = !equals a b := by
  rw [bne, beq_eq_equals]

/-! ## Every interval is a constructor's result -/

/-- **Every interval is a constructor's result**: `bottom`, `top`, or a
result of `boundedBelow`, `boundedAbove` or `finite` (`high` and `low` are
`boundedBelow MAX` and `boundedAbove MIN`). So `Interval n` holds exactly
the values the C++ constructors produce. -/
theorem eq_constructor (a : Interval n) :
    a = bottom ∨ a = top ∨ (∃ lb h, a = boundedBelow lb h) ∨ (∃ ub h, a = boundedAbove ub h) ∨
      ∃ lb ub h, a = finite lb ub h := by
  obtain ⟨⟨lb, ub⟩, hwf⟩ := a
  rcases hwf with hle | hbot
  · -- A bound that is not `MIN` or `MAX` passes the constructors' checks.
    have hMin : lb ≠ intMin n → (intMin n).slt lb = true := fun h => by
      have := le_toInt lb
      have := mt eq_intMin_iff_toInt.mpr h
      rw [slt_iff_toInt_lt, toInt_intMin']
      omega
    have hMax : ub ≠ intMax n → ub.slt (intMax n) = true := fun h => by
      have := toInt_le_two_pow_sub_one ub
      have := mt eq_intMax_iff_toInt.mpr h
      rw [slt_iff_toInt_lt, toInt_intMax]
      omega
    by_cases hl : lb = intMin n <;> by_cases hu : ub = intMax n
    · subst hl hu
      exact Or.inr (Or.inl rfl)
    · subst hl
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ub, hMax hu, rfl⟩)))
    · subst hu
      exact Or.inr (Or.inr (Or.inl ⟨lb, hMin hl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨lb, ub, ⟨hMin hl, hle, hMax hu⟩, rfl⟩)))
  · exact Or.inl (Subtype.ext hbot)

/-! ## The best interval for a set of integers -/

/-- A predicate on the naturals that holds at `0` has a largest witness at
or below any bound. The searches below run this over a bound's distance
from `MIN`, or from `MAX`, so neither has to find a least or greatest
element of an arbitrary set of integers. -/
private theorem exists_greatest_le {P : Nat → Prop} (B : Nat) (h0 : P 0) :
    ∃ k, k ≤ B ∧ P k ∧ ∀ j, j ≤ B → P j → j ≤ k := by
  induction B with
  | zero => exact ⟨0, Nat.le_refl 0, h0, fun _ hj _ => hj⟩
  | succ B ih =>
    by_cases h : P (B + 1)
    · exact ⟨B + 1, Nat.le_refl _, h, fun _ hj _ => hj⟩
    · obtain ⟨k, hkB, hk, hmax⟩ := ih
      refine ⟨k, by omega, hk, fun j hj hjP => ?_⟩
      by_cases hjB : j ≤ B
      · exact hmax j hjB hjP
      · have : j = B + 1 := by omega
        exact absurd (this ▸ hjP) h

/-- There are `2^n` bounds, so the distance from `MIN` to `MAX`, and back,
fits below `2^n`. -/
private theorem two_pow_cast : ((2 ^ n : Nat) : Int) = 2 * 2 ^ (n - 1) := by
  have hn := Nat.pos_of_neZero n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Int.pow_succ, Int.mul_comm]

/-- The tightest lower bound for `S`, found on its own: `MIN`, which means
-infinity and so always fits, or the largest stored bound at or below every
integer of `S`. -/
private theorem exists_greatest_lowerBound (S : Int → Prop) :
    ∃ l : BitVec n, (l.toInt = -2 ^ (n - 1) ∨ ∀ x, S x → l.toInt ≤ x) ∧
      ∀ l' : BitVec n, (l'.toInt = -2 ^ (n - 1) ∨ ∀ x, S x → l'.toInt ≤ x) →
        l'.toInt ≤ l.toInt := by
  obtain ⟨k, -, ⟨l, hlk, hl⟩, hmax⟩ := exists_greatest_le
    (P := fun k => ∃ l : BitVec n, l.toInt = -2 ^ (n - 1) + (k : Int) ∧
      (l.toInt = -2 ^ (n - 1) ∨ ∀ x, S x → l.toInt ≤ x)) (2 ^ n)
    ⟨intMin n, by simp [toInt_intMin'], Or.inl toInt_intMin'⟩
  refine ⟨l, hl, fun l' hl' => ?_⟩
  have := le_toInt l'
  have := toInt_le_two_pow_sub_one l'
  have := two_pow_cast (n := n)
  have := two_pow_pos (n := n)
  have hj := hmax (l'.toInt + 2 ^ (n - 1)).toNat (by omega) ⟨l', by omega, hl'⟩
  omega

/-- The tightest upper bound, dually: `MAX`, which means +infinity, or the
smallest stored bound at or above every integer of `S`. -/
private theorem exists_least_upperBound (S : Int → Prop) :
    ∃ u : BitVec n, (u.toInt = 2 ^ (n - 1) - 1 ∨ ∀ x, S x → x ≤ u.toInt) ∧
      ∀ u' : BitVec n, (u'.toInt = 2 ^ (n - 1) - 1 ∨ ∀ x, S x → x ≤ u'.toInt) →
        u.toInt ≤ u'.toInt := by
  obtain ⟨k, -, ⟨u, huk, hu⟩, hmax⟩ := exists_greatest_le
    (P := fun k => ∃ u : BitVec n, u.toInt = 2 ^ (n - 1) - 1 - (k : Int) ∧
      (u.toInt = 2 ^ (n - 1) - 1 ∨ ∀ x, S x → x ≤ u.toInt)) (2 ^ n)
    ⟨intMax n, by simp [toInt_intMax], Or.inl toInt_intMax⟩
  refine ⟨u, hu, fun u' hu' => ?_⟩
  have := le_toInt u'
  have := toInt_le_two_pow_sub_one u'
  have := two_pow_cast (n := n)
  have := two_pow_pos (n := n)
  have hj := hmax (2 ^ (n - 1) - 1 - u'.toInt).toNat (by omega) ⟨u', by omega, hu'⟩
  omega

/-- Every set of integers has a smallest interval holding it. The empty set
gets bottom; otherwise the two independently tightest bounds are in order,
because either one of them is infinite or an integer of `S` lies between
them. This covers one bit, where `0` is `MAX`, and sets that reach past
`MIN` or `MAX`, in the same argument. -/
private theorem exists_best_abstraction (S : Int → Prop) :
    ∃ a : Interval n, (∀ x, S x → gamma a x) ∧
      ∀ b, (∀ x, S x → gamma b x) → leq a b = true := by
  by_cases hS : ∃ x, S x
  · obtain ⟨x0, hx0⟩ := hS
    obtain ⟨l, hl, hlmax⟩ := exists_greatest_lowerBound (n := n) S
    obtain ⟨u, hu, humin⟩ := exists_least_upperBound (n := n) S
    have hle : l.toInt ≤ u.toInt := by
      have := le_toInt l
      have := toInt_le_two_pow_sub_one l
      have := le_toInt u
      have := toInt_le_two_pow_sub_one u
      have hl0 : l.toInt = -2 ^ (n - 1) ∨ l.toInt ≤ x0 :=
        hl.imp id fun h => h x0 hx0
      have hu0 : u.toInt = 2 ^ (n - 1) - 1 ∨ x0 ≤ u.toInt :=
        hu.imp id fun h => h x0 hx0
      omega
    refine ⟨⟨⟨l, u⟩, Raw.WF_of_toInt_le hle⟩, ?_, ?_⟩
    · intro x hx
      simp only [gamma, Raw.gamma_iff_toInt]
      exact ⟨hle, hl.imp id fun h => h x hx, hu.imp id fun h => h x hx⟩
    · intro b hb
      rw [leq_iff_toInt]
      -- Each bound of `b` fits `S`, so the searches above already found a
      -- bound at least as tight. `b` cannot be bottom here, since it holds
      -- `x0`, and the argument does not need to say so.
      right
      constructor
      · apply hlmax
        by_cases hm : b.val.lb.toInt = -2 ^ (n - 1)
        · exact Or.inl hm
        · right
          intro x hx
          have hb' := hb x hx
          simp only [gamma, Raw.gamma_iff_toInt] at hb'
          omega
      · apply humin
        by_cases hm : b.val.ub.toInt = 2 ^ (n - 1) - 1
        · exact Or.inl hm
        · right
          intro x hx
          have hb' := hb x hx
          simp only [gamma, Raw.gamma_iff_toInt] at hb'
          omega
  · exact ⟨bottom, fun x hx => (hS ⟨x, hx⟩).elim, fun b _ => bottom_leq b⟩

/-- **Best abstraction**: `alpha S` is the smallest interval holding the
set of integers `S`, written as a predicate, as `gamma a` is. Its defining
property is `alpha_leq_iff`, the Galois law with `gamma`.

`alpha` is mathematics, not a C++ operation, and `noncomputable` says so:
Sparta has no function from an arbitrary set of integers, and nothing
computes this one. It stands with `gamma`, which is also specification
only, and it is what lets a theorem say an operation gives the best
interval rather than merely a sound one. -/
noncomputable def alpha (S : Int → Prop) : Interval n :=
  Classical.choose (exists_best_abstraction S)

private theorem alpha_spec (S : Int → Prop) :
    (∀ x, S x → gamma (alpha S : Interval n) x) ∧
      ∀ b : Interval n, (∀ x, S x → gamma b x) → leq (alpha S) b = true :=
  Classical.choose_spec (exists_best_abstraction S)

/-- **Best abstraction loses nothing**: `alpha S` holds every integer of
`S`. -/
theorem gamma_alpha (S : Int → Prop) {x : Int} (hx : S x) : gamma (alpha S : Interval n) x :=
  (alpha_spec S).1 x hx

/-- **The Galois law**: an interval lies above `alpha S` exactly when it
holds every integer of `S`. So `alpha S` is the least of the intervals
holding `S`, and `alpha` and `gamma` form a Galois connection between
sets of integers and intervals. -/
theorem alpha_leq_iff (S : Int → Prop) (a : Interval n) :
    leq (alpha S) a = true ↔ ∀ x, S x → gamma a x :=
  ⟨fun h x hx => gamma_mono h x (gamma_alpha S hx), (alpha_spec S).2 a⟩

/-- **Abstracting an interval's own integers gives it back**: `alpha` adds
nothing when the set already is an interval. -/
theorem alpha_gamma (a : Interval n) : alpha (gamma a) = a :=
  leq_antisymm ((alpha_leq_iff (gamma a) a).mpr fun _ hx => hx)
    ((leq_iff a (alpha (gamma a))).mpr fun _ hx => gamma_alpha (gamma a) hx)

/-- **A larger set gets a larger best interval.** -/
theorem alpha_mono {S T : Int → Prop} (h : ∀ x, S x → T x) :
    leq (alpha S : Interval n) (alpha T) = true :=
  (alpha_leq_iff S (alpha T)).mpr fun x hx => gamma_alpha T (h x hx)

end LeanSparta.Interval
