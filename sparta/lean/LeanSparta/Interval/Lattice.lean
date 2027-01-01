/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Interval.Basic

/-!
# The lattice operations of intervals

`IntervalDomain`'s `join_with`, `meet_with`, `widen_with` and
`narrow_with`. `Basic.lean` proves the order they work in: `leq` is
inclusion and a partial order, and `alpha S` is the best interval for any
set of integers `S`.

What is proven, for every positive width `n` and all intervals the public
interface can produce:
- join is the least upper bound (`leq_join_left`, `leq_join_right`,
  `join_least`, `join_leq_iff`), so it keeps every integer of either
  argument (`gamma_join_superset`); in one equation it's `alpha` of the
  union (`join_eq_alpha`);
- meet keeps exactly the integers of both arguments (`gamma_meet_iff`), and
  is the greatest lower bound (`meet_leq_left`, `meet_leq_right`,
  `meet_greatest`, `leq_meet_iff`); both are commutative as
  representations (`join_comm`, `meet_comm`);
- any family of intervals has a least upper bound and a greatest lower
  bound too, named by `alpha` of the union and of the intersection, with
  the empty family included (`leq_alpha_union`, `alpha_union_least`,
  `alpha_inter_leq`, `alpha_inter_greatest`);
- widening is an upper bound of both arguments (`leq_widen_left`,
  `leq_widen_right`, `gamma_widen`). It replaces a bottom left argument by
  the right one; otherwise it only moves bounds of its left argument to
  infinity (`widen_lb`, `widen_ub`). So each change lowers `rank`
  (`widen_stable`);
- narrowing lies between the meet and its left argument (`meet_leq_narrow`,
  `narrow_leq_left`), so it keeps every integer both arguments hold
  (`gamma_narrow`) and stays above a right argument that lies below its
  left one (`leq_narrow_of_leq`). When its result is not bottom, it has
  replaced only infinite bounds of its left argument (`narrow_lb`,
  `narrow_ub`), so each change raises `rank` (`narrow_stable`).

Widening exists even though a fixed width has finitely many intervals,
because finiteness alone gives a useless bound: raising an upper bound one
integer at a time runs through `2^n` intervals, which for 64-bit bounds
is no bound an analysis can wait for. `rank` is at most three, so an
iteration that feeds each widening or narrowing result back as its left
argument stops changing altogether, whatever sequence of right arguments
it meets (`widen_stabilizes`, `narrow_stabilizes`). Join, like any hull
of two intervals, can add integers neither argument holds; that much is
a direct consequence of `join_eq_alpha` rather than a theorem here.

The functional operations here also give the results of the base class's
copying `join`, `meet`, `widening` and `narrowing`, which copy their object
and call the in-place operation.
-/

namespace LeanSparta.Interval

open BitVec

/-- `std::min(a, b)` on signed bounds, with its tie rule: `b < a ? b : a`. -/
def smin {n : Nat} (a b : BitVec n) : BitVec n := if b.slt a then b else a

/-- `std::max(a, b)` on signed bounds, with its tie rule: `a < b ? b : a`. -/
def smax {n : Nat} (a b : BitVec n) : BitVec n := if a.slt b then b else a

theorem toInt_smin {n : Nat} (a b : BitVec n) : (smin a b).toInt = min a.toInt b.toInt := by
  unfold smin
  split <;> rename_i h
  · have := slt_iff_toInt_lt.mp h
    omega
  · have := mt slt_iff_toInt_lt.mpr h
    omega

theorem toInt_smax {n : Nat} (a b : BitVec n) : (smax a b).toInt = max a.toInt b.toInt := by
  unfold smax
  split <;> rename_i h
  · have := slt_iff_toInt_lt.mp h
    omega
  · have := mt slt_iff_toInt_lt.mpr h
    omega

namespace Raw

variable {n : Nat}

/-- `join_with(that)`, as written in the header:
```
m_lb = std::min(m_lb, that.m_lb);
m_ub = std::max(m_ub, that.m_ub);
```
It has no bottom check: bottom's encoding `{MAX, MIN}` leaves the other
argument unchanged. Each assignment reads only the field it writes, so the
pair built from the old values is also the result of `a.join_with(a)`. -/
def join (a b : Raw n) : Raw n := ⟨smin a.lb b.lb, smax a.ub b.ub⟩

/-- The last step of `meet_with` and `narrow_with`,
`if (is_bottom()) set_to_bottom();`: an empty pair is stored as `bottom()`,
and every other pair is kept. -/
def normalize (r : Raw n) : Raw n := if r.isBottom then bottom else r

/-- `meet_with(that)`, as written in the header:
```
m_lb = std::max(m_lb, that.m_lb);
m_ub = std::min(m_ub, that.m_ub);
if (is_bottom()) set_to_bottom();
```
-/
def meet (a b : Raw n) : Raw n := normalize ⟨smax a.lb b.lb, smin a.ub b.ub⟩

/-- `widen_with(that)`, as written in the header:
```
if (is_bottom()) { *this = that; return; }
if (that.m_lb < m_lb) m_lb = MIN;
if (m_ub < that.m_ub) m_ub = MAX;
```
-/
def widen (a b : Raw n) : Raw n :=
  if a.isBottom then b
  else ⟨if b.lb.slt a.lb then intMin n else a.lb, if a.ub.slt b.ub then intMax n else a.ub⟩

/-- `narrow_with(that)`, as written in the header:
```
if (that.is_bottom()) { set_to_bottom(); return; }
if (m_lb == MIN) m_lb = that.m_lb;
if (m_ub == MAX) m_ub = that.m_ub;
if (is_bottom()) set_to_bottom();
```
-/
def narrow (a b : Raw n) : Raw n :=
  if b.isBottom then bottom
  else normalize ⟨if a.lb = intMin n then b.lb else a.lb, if a.ub = intMax n then b.ub else a.ub⟩

/-! ### The operations in terms of integers, and `WF` -/

theorem join_toInt (a b : Raw n) :
    (a.join b).lb.toInt = min a.lb.toInt b.lb.toInt ∧
      (a.join b).ub.toInt = max a.ub.toInt b.ub.toInt :=
  ⟨toInt_smin _ _, toInt_smax _ _⟩

/-- `normalize` keeps a pair whose bounds are in order, and gives `bottom`
otherwise. -/
theorem normalize_cases (r : Raw n) :
    (r.lb.toInt ≤ r.ub.toInt ∧ r.normalize = r) ∨ (r.ub.toInt < r.lb.toInt ∧ r.normalize = bottom) := by
  cases h : r.isBottom
  · exact Or.inl ⟨not_isBottom_iff_toInt.mp h, by simp [normalize, h]⟩
  · exact Or.inr ⟨isBottom_iff_toInt.mp h, by simp [normalize, h]⟩

theorem WF_normalize (r : Raw n) : r.normalize.WF := by
  rcases normalize_cases r with ⟨h, hr⟩ | ⟨-, hr⟩
  · rw [hr]
    exact WF_of_toInt_le h
  · rw [hr]
    exact WF_bottom

/-- The meet is the pair of the larger lower bound and the smaller upper
bound, or `bottom` when that pair is empty. -/
theorem meet_cases (a b : Raw n) :
    (max a.lb.toInt b.lb.toInt ≤ min a.ub.toInt b.ub.toInt ∧
        (a.meet b).lb.toInt = max a.lb.toInt b.lb.toInt ∧
        (a.meet b).ub.toInt = min a.ub.toInt b.ub.toInt) ∨
      (min a.ub.toInt b.ub.toInt < max a.lb.toInt b.lb.toInt ∧ a.meet b = bottom) := by
  rcases normalize_cases ⟨smax a.lb b.lb, smin a.ub b.ub⟩ with ⟨h, hr⟩ | ⟨h, hr⟩
  · left
    rw [meet, hr]
    simp only [toInt_smax, toInt_smin, and_true] at h ⊢
    exact h
  · right
    rw [meet, hr]
    simp only [toInt_smax, toInt_smin] at h
    exact ⟨h, rfl⟩

theorem widen_of_isBottom {a : Raw n} (b : Raw n) (ha : a.isBottom = true) : a.widen b = b := by
  simp [widen, ha]

theorem widen_of_not_isBottom {a : Raw n} (b : Raw n) (ha : a.isBottom = false) :
    a.widen b = ⟨if b.lb.slt a.lb then intMin n else a.lb, if a.ub.slt b.ub then intMax n else a.ub⟩ := by
  simp [widen, ha]

theorem narrow_of_isBottom (a : Raw n) {b : Raw n} (hb : b.isBottom = true) : a.narrow b = bottom := by
  simp [narrow, hb]

theorem WF_meet (a b : Raw n) : (a.meet b).WF := WF_normalize _

theorem WF_narrow (a b : Raw n) : (a.narrow b).WF := by
  cases hb : b.isBottom
  · simp only [narrow, hb, Bool.false_eq_true, ↓reduceIte]
    exact WF_normalize _
  · rw [narrow_of_isBottom a hb]
    exact WF_bottom

variable [NeZero n]

theorem normalize_of_not_isBottom {r : Raw n} (h : r.normalize.isBottom = false) : r.normalize = r := by
  cases hr : r.isBottom
  · simp [normalize, hr]
  · simp [normalize, hr, isBottom_bottom] at h

/-- Widening a non-bottom `a` moves a lower bound that `b` undercuts to
`MIN` and an upper bound that `b` exceeds to `MAX`, and keeps the others. -/
theorem widen_cases {a : Raw n} (b : Raw n) (ha : a.isBottom = false) :
    ((b.lb.toInt < a.lb.toInt ∧ (a.widen b).lb.toInt = -2 ^ (n - 1)) ∨
        (a.lb.toInt ≤ b.lb.toInt ∧ (a.widen b).lb.toInt = a.lb.toInt)) ∧
      ((a.ub.toInt < b.ub.toInt ∧ (a.widen b).ub.toInt = 2 ^ (n - 1) - 1) ∨
        (b.ub.toInt ≤ a.ub.toInt ∧ (a.widen b).ub.toInt = a.ub.toInt)) := by
  simp only [widen, ha, Bool.false_eq_true, ↓reduceIte]
  constructor
  · split <;> rename_i h
    · exact Or.inl ⟨slt_iff_toInt_lt.mp h, toInt_intMin'⟩
    · exact Or.inr ⟨by have := mt slt_iff_toInt_lt.mpr h; omega, rfl⟩
  · split <;> rename_i h
    · exact Or.inl ⟨slt_iff_toInt_lt.mp h, toInt_intMax⟩
    · exact Or.inr ⟨by have := mt slt_iff_toInt_lt.mpr h; omega, rfl⟩

/-- Narrowing by a non-bottom `b` replaces an infinite bound of `a` by `b`'s
bound and keeps a finite one, giving the pair `L`, `U`; the result is that
pair, or `bottom` when it is empty. -/
theorem narrow_cases (a : Raw n) {b : Raw n} (hb : b.isBottom = false) :
    ∃ L U : Int,
      ((a.lb.toInt = -2 ^ (n - 1) ∧ L = b.lb.toInt) ∨ (a.lb.toInt ≠ -2 ^ (n - 1) ∧ L = a.lb.toInt)) ∧
      ((a.ub.toInt = 2 ^ (n - 1) - 1 ∧ U = b.ub.toInt) ∨
        (a.ub.toInt ≠ 2 ^ (n - 1) - 1 ∧ U = a.ub.toInt)) ∧
      ((L ≤ U ∧ (a.narrow b).lb.toInt = L ∧ (a.narrow b).ub.toInt = U) ∨
        (U < L ∧ a.narrow b = bottom)) := by
  simp only [narrow, hb, Bool.false_eq_true, ↓reduceIte]
  refine ⟨(if a.lb = intMin n then b.lb else a.lb).toInt,
    (if a.ub = intMax n then b.ub else a.ub).toInt, ?_, ?_, ?_⟩
  · split <;> rename_i h
    · exact Or.inl ⟨eq_intMin_iff_toInt.mp h, rfl⟩
    · exact Or.inr ⟨mt eq_intMin_iff_toInt.mpr h, rfl⟩
  · split <;> rename_i h
    · exact Or.inl ⟨eq_intMax_iff_toInt.mp h, rfl⟩
    · exact Or.inr ⟨mt eq_intMax_iff_toInt.mpr h, rfl⟩
  · rcases normalize_cases ⟨if a.lb = intMin n then b.lb else a.lb,
        if a.ub = intMax n then b.ub else a.ub⟩ with ⟨h, hr⟩ | ⟨h, hr⟩ <;> rw [hr]
    · exact Or.inl ⟨h, rfl, rfl⟩
    · exact Or.inr ⟨h, rfl⟩

/-- A non-bottom narrowing is the pair before the bottom check. -/
theorem narrow_of_not_isBottom {a b : Raw n} (h : (a.narrow b).isBottom = false) :
    a.narrow b = ⟨if a.lb = intMin n then b.lb else a.lb, if a.ub = intMax n then b.ub else a.ub⟩ := by
  cases hb : b.isBottom
  · simp only [narrow, hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact normalize_of_not_isBottom h
  · -- Narrowing by bottom gives bottom, which the hypothesis excludes.
    rw [narrow_of_isBottom a hb, isBottom_bottom] at h
    cases h

theorem WF_join {a b : Raw n} (ha : a.WF) (hb : b.WF) : (a.join b).WF := by
  have := a.bounds
  have := b.bounds
  have := join_toInt a b
  rw [WF_iff_toInt] at ha hb ⊢
  omega

theorem WF_widen {a b : Raw n} (hb : b.WF) : (a.widen b).WF := by
  cases ha : a.isBottom
  · have := a.bounds
    have := not_isBottom_iff_toInt.mp ha
    have := widen_cases b ha
    exact WF_of_toInt_le (by omega)
  · rw [widen_of_isBottom b ha]
    exact hb

end Raw

variable {n : Nat} [NeZero n]

/-- The result of `join_with(that)`, and of the base class's copying
`join(that)`. -/
def join (a b : Interval n) : Interval n := ⟨a.val.join b.val, Raw.WF_join a.property b.property⟩

/-- The result of `meet_with(that)`, and of the base class's copying
`meet(that)`. -/
def meet (a b : Interval n) : Interval n := ⟨a.val.meet b.val, Raw.WF_meet a.val b.val⟩

/-- The result of `widen_with(that)`, and of the base class's copying
`widening(that)`. -/
def widen (a b : Interval n) : Interval n := ⟨a.val.widen b.val, Raw.WF_widen b.property⟩

/-- The result of `narrow_with(that)`, and of the base class's copying
`narrowing(that)`. -/
def narrow (a b : Interval n) : Interval n := ⟨a.val.narrow b.val, Raw.WF_narrow a.val b.val⟩

/-! ## Join -/

theorem leq_join_left (a b : Interval n) : leq a (join a b) = true := by
  have := Raw.join_toInt a.val b.val
  rw [leq_iff_toInt]
  simp only [join]
  omega

theorem leq_join_right (a b : Interval n) : leq b (join a b) = true := by
  have := Raw.join_toInt a.val b.val
  rw [leq_iff_toInt]
  simp only [join]
  omega

/-- Join lies below every upper bound of both arguments; with
`leq_join_left` and `leq_join_right`, **join is the least upper bound**. -/
theorem join_least {a b c : Interval n} (hac : leq a c = true) (hbc : leq b c = true) :
    leq (join a b) c = true := by
  have ha := Raw.WF_iff_toInt.mp a.property
  have hb := Raw.WF_iff_toInt.mp b.property
  have := Raw.join_toInt a.val b.val
  have := a.val.bounds
  have := b.val.bounds
  rw [leq_iff_toInt] at hac hbc ⊢
  simp only [join]
  -- `WF` leaves `bottom` as the only empty encoding, and its extreme bounds
  -- `{MAX, MIN}` drop out of `min` and `max`.
  omega

/-- **Join loses no integer** of either argument. -/
theorem gamma_join_superset {a b : Interval n} {x : Int} (h : gamma a x ∨ gamma b x) :
    gamma (join a b) x :=
  h.elim (gamma_mono (leq_join_left a b) x) (gamma_mono (leq_join_right a b) x)

theorem join_leq_iff {a b c : Interval n} :
    leq (join a b) c = true ↔ leq a c = true ∧ leq b c = true :=
  ⟨fun h => ⟨leq_trans (leq_join_left a b) h, leq_trans (leq_join_right a b) h⟩,
    fun h => join_least h.1 h.2⟩

theorem join_comm (a b : Interval n) : join a b = join b a :=
  leq_antisymm (join_least (leq_join_right b a) (leq_join_left b a))
    (join_least (leq_join_right a b) (leq_join_left a b))

/-- **Join is the best interval for the union**: the C++'s `join_with`
computes `alpha` of the integers of either argument, which is why it can
add integers between them and can't add any others. -/
theorem join_eq_alpha (a b : Interval n) :
    join a b = alpha (fun x => gamma a x ∨ gamma b x) :=
  leq_antisymm
    (join_least
      ((leq_iff a _).mpr fun _ hx => gamma_alpha _ (Or.inl hx))
      ((leq_iff b _).mpr fun _ hx => gamma_alpha _ (Or.inr hx)))
    ((alpha_leq_iff _ (join a b)).mpr fun _ hx => gamma_join_superset hx)

/-! ## Meet -/

/-- **Meet is intersection**: an integer is in the meet exactly when it is
in both arguments. -/
theorem gamma_meet_iff (a b : Interval n) (x : Int) :
    gamma (meet a b) x ↔ gamma a x ∧ gamma b x := by
  have := two_pow_pos (n := n)
  have := a.val.bounds
  have := b.val.bounds
  simp only [gamma, meet, Raw.gamma_iff_toInt]
  -- The larger lower bound is `MIN` exactly when both are, and the smaller
  -- upper bound is `MAX` exactly when both are.
  rcases Raw.meet_cases a.val b.val with ⟨h, hlb, hub⟩ | ⟨h, hbot⟩
  · rw [hlb, hub]
    omega
  · rw [hbot, Raw.bottom_toInt.1, Raw.bottom_toInt.2]
    omega

theorem meet_leq_left (a b : Interval n) : leq (meet a b) a = true :=
  (leq_iff _ _).mpr fun x hx => ((gamma_meet_iff a b x).mp hx).1

theorem meet_leq_right (a b : Interval n) : leq (meet a b) b = true :=
  (leq_iff _ _).mpr fun x hx => ((gamma_meet_iff a b x).mp hx).2

/-- Meet lies above every lower bound of both arguments; with
`meet_leq_left` and `meet_leq_right`, **meet is the greatest lower
bound**. -/
theorem meet_greatest {a b c : Interval n} (hca : leq c a = true) (hcb : leq c b = true) :
    leq c (meet a b) = true :=
  (leq_iff _ _).mpr fun x hx =>
    (gamma_meet_iff a b x).mpr ⟨gamma_mono hca x hx, gamma_mono hcb x hx⟩

theorem leq_meet_iff {a b c : Interval n} :
    leq c (meet a b) = true ↔ leq c a = true ∧ leq c b = true :=
  ⟨fun h => ⟨leq_trans h (meet_leq_left a b), leq_trans h (meet_leq_right a b)⟩,
    fun h => meet_greatest h.1 h.2⟩

theorem meet_comm (a b : Interval n) : meet a b = meet b a :=
  gamma_injective fun x => by rw [gamma_meet_iff, gamma_meet_iff, _root_.and_comm]

/-! ## Bounds of a family

Join and meet take two intervals in the C++, but the order has bounds for
any family at all, and `alpha` names them: the least upper bound is
`alpha` of the union of the integers described, and the greatest lower
bound is `alpha` of their intersection. These four theorems are
mathematics about the model — Sparta has no operation on a family — and
the empty family needs no separate case, since the least interval above
nothing is bottom and the greatest below nothing is top. -/

theorem leq_alpha_union {ι : Type} (a : ι → Interval n) (i : ι) :
    leq (a i) (alpha (fun x => ∃ j, gamma (a j) x)) = true :=
  (leq_iff _ _).mpr fun _ hx => gamma_alpha _ ⟨i, hx⟩

/-- `alpha` of the union lies below every upper bound of the family; with
`leq_alpha_union`, **it's the least upper bound of the family**. -/
theorem alpha_union_least {ι : Type} (a : ι → Interval n) {b : Interval n}
    (h : ∀ i, leq (a i) b = true) : leq (alpha (fun x => ∃ j, gamma (a j) x)) b = true :=
  (alpha_leq_iff _ b).mpr fun x hx => by
    obtain ⟨i, hx⟩ := hx
    exact gamma_mono (h i) x hx

theorem alpha_inter_leq {ι : Type} (a : ι → Interval n) (i : ι) :
    leq (alpha (fun x => ∀ j, gamma (a j) x)) (a i) = true :=
  (alpha_leq_iff _ _).mpr fun _ hx => hx i

/-- `alpha` of the intersection lies above every lower bound of the
family; with `alpha_inter_leq`, **it's the greatest lower bound of the
family**. The proof is where `alpha_gamma` earns its keep: a lower bound
is `alpha` of its own integers, and those lie in the intersection. -/
theorem alpha_inter_greatest {ι : Type} (a : ι → Interval n) {b : Interval n}
    (h : ∀ i, leq b (a i) = true) : leq b (alpha (fun x => ∀ j, gamma (a j) x)) = true := by
  rw [← alpha_gamma b]
  exact alpha_mono fun x hx i => gamma_mono (h i) x hx

/-! ## Widening -/

theorem leq_widen_left (a b : Interval n) : leq a (widen a b) = true := by
  cases ha : a.isBottom
  · have := Raw.widen_cases b.val ha
    have := a.val.bounds
    rw [leq_iff_toInt]
    simp only [widen]
    omega
  · rw [(isBottom_iff a).mp ha]
    exact bottom_leq _

theorem leq_widen_right (a b : Interval n) : leq b (widen a b) = true := by
  cases ha : a.isBottom
  · have := Raw.widen_cases b.val ha
    have := b.val.bounds
    rw [leq_iff_toInt]
    simp only [widen]
    omega
  · have : widen a b = b := Subtype.ext (Raw.widen_of_isBottom b.val ha)
    rw [this]
    exact leq_refl b

/-- **Widening loses no integer** of either argument. -/
theorem gamma_widen {a b : Interval n} {x : Int} (h : gamma a x ∨ gamma b x) :
    gamma (widen a b) x :=
  h.elim (gamma_mono (leq_widen_left a b) x) (gamma_mono (leq_widen_right a b) x)

/-- Widening a non-bottom interval moves its lower bound to `MIN` when the
other lower bound is smaller, and keeps it otherwise. -/
theorem widen_lb (a b : Interval n) (ha : a.isBottom = false) :
    (widen a b).val.lb = if b.val.lb.slt a.val.lb then intMin n else a.val.lb := by
  simp only [widen]
  rw [Raw.widen_of_not_isBottom b.val ha]

/-- Widening a non-bottom interval moves its upper bound to `MAX` when the
other upper bound is larger, and keeps it otherwise. -/
theorem widen_ub (a b : Interval n) (ha : a.isBottom = false) :
    (widen a b).val.ub = if a.val.ub.slt b.val.ub then intMax n else a.val.ub := by
  simp only [widen]
  rw [Raw.widen_of_not_isBottom b.val ha]

/-- The number of finite bounds of a non-bottom interval, and 3 for bottom:
more than any non-bottom interval has. Widening lowers it, and narrowing
raises it, at each change. -/
def rank (a : Interval n) : Nat :=
  if a.isBottom then 3
  else (if a.val.lb = intMin n then 0 else 1) + (if a.val.ub = intMax n then 0 else 1)

omit [NeZero n] in
/-- One bound's share of `rank` does not grow when the bound either stays or
becomes its limit, and it falls when the bound changes. -/
private theorem boundRank_le {old new limit : BitVec n} (h : new = limit ∨ new = old) :
    (if new = limit then 0 else 1 : Nat) ≤ (if old = limit then 0 else 1) ∧
      (new ≠ old → (if new = limit then 0 else 1 : Nat) < (if old = limit then 0 else 1)) := by
  rcases h with rfl | rfl
  · constructor
    · simp
    · intro hne
      simp [Ne.symm hne]
  · simp

omit [NeZero n] in
/-- The dual: one bound's share of `rank` does not fall when the bound either
stays or was at its limit, and it grows when the bound changes. -/
private theorem le_boundRank {old new limit : BitVec n} (h : old = limit ∨ new = old) :
    (if old = limit then 0 else 1 : Nat) ≤ (if new = limit then 0 else 1) ∧
      (new ≠ old → (if old = limit then 0 else 1 : Nat) < (if new = limit then 0 else 1)) := by
  rcases h with rfl | rfl
  · constructor
    · simp
    · intro hne
      simp [hne]
  · simp

/-- Two intervals with the same bounds are equal; so a changed interval has a
changed bound. -/
private theorem lb_ne_or_ub_ne {a b : Interval n} (h : a ≠ b) : a.val.lb ≠ b.val.lb ∨ a.val.ub ≠ b.val.ub := by
  by_cases hlb : a.val.lb = b.val.lb
  · exact Or.inr fun hub => h (Subtype.ext (Raw.ext hlb hub))
  · exact Or.inl hlb

/-- **Each widening change lowers `rank`**: widening changes an interval
only by replacing bottom with a non-bottom interval or by making one or both
finite bounds infinite. -/
theorem widen_stable (a b : Interval n) (h : widen a b ≠ a) : rank (widen a b) < rank a := by
  cases ha : a.isBottom
  · have hw' : (widen a b).isBottom = false := by
      have := Raw.widen_cases b.val ha
      have := a.val.bounds
      have := Raw.not_isBottom_iff_toInt.mp ha
      exact Raw.not_isBottom_iff_toInt.mpr (by simp only [widen]; omega)
    have hlb := boundRank_le (new := (widen a b).val.lb) (old := a.val.lb) (limit := intMin n) (by
      rw [widen_lb a b ha]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl)
    have hub := boundRank_le (new := (widen a b).val.ub) (old := a.val.ub) (limit := intMax n) (by
      rw [widen_ub a b ha]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl)
    simp only [rank, ha, hw', Bool.false_eq_true, ↓reduceIte]
    rcases lb_ne_or_ub_ne h with hne | hne
    · have := hlb.2 hne
      omega
    · have := hub.2 hne
      omega
  · -- Widening bottom gives `b`, which is not bottom, since bottom has one
    -- representation and `widen a b ≠ a`.
    have hab : widen a b = b := Subtype.ext (Raw.widen_of_isBottom b.val ha)
    have hb : b.isBottom = false := by
      cases hb : b.isBottom
      · rfl
      · exact absurd (by rw [hab, (isBottom_iff a).mp ha, (isBottom_iff b).mp hb]) h
    rw [hab]
    simp only [rank, ha, hb, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> omega

/-! ## Narrowing -/

theorem narrow_leq_left (a b : Interval n) : leq (narrow a b) a = true := by
  cases hb : b.isBottom
  · have ha := Raw.WF_iff_toInt.mp a.property
    have := a.val.bounds
    have := b.val.bounds
    have := two_pow_pos (n := n)
    obtain ⟨L, U, hL, hU, h⟩ := Raw.narrow_cases a.val hb
    rw [leq_iff_toInt]
    simp only [narrow]
    rcases h with ⟨h, hlb, hub⟩ | ⟨-, hbot⟩
    · rw [hlb, hub]
      omega
    · rw [hbot, Raw.bottom_toInt.1, Raw.bottom_toInt.2]
      omega
  · have : narrow a b = bottom := Subtype.ext (Raw.narrow_of_isBottom a.val hb)
    rw [this]
    exact bottom_leq a

/-- **Narrowing lies above the meet.** -/
theorem meet_leq_narrow (a b : Interval n) : leq (meet a b) (narrow a b) = true := by
  have := a.val.bounds
  have := b.val.bounds
  have := two_pow_pos (n := n)
  rcases Raw.meet_cases a.val b.val with ⟨hm, hmlb, hmub⟩ | ⟨-, hbot⟩
  · -- A non-empty meet means both arguments are non-bottom.
    have hb : b.val.isBottom = false := by rw [Raw.not_isBottom_iff_toInt]; omega
    obtain ⟨L, U, hL, hU, h⟩ := Raw.narrow_cases a.val hb
    rw [leq_iff_toInt]
    simp only [meet, narrow]
    rw [hmlb, hmub]
    rcases h with ⟨h, hlb, hub⟩ | ⟨h, -⟩
    · rw [hlb, hub]
      omega
    · omega
  · have : meet a b = bottom := Subtype.ext hbot
    rw [this]
    exact bottom_leq _

/-- **Narrowing stays above a smaller right argument**: when `b` lies below
`a`, it also lies below `narrow a b`. -/
theorem leq_narrow_of_leq {a b : Interval n} (h : leq b a = true) : leq b (narrow a b) = true :=
  leq_trans (meet_greatest h (leq_refl b)) (meet_leq_narrow a b)

/-- When narrowing gives a non-bottom result, its lower bound is the right
argument's if the left argument's was infinite, and the left argument's
otherwise. -/
theorem narrow_lb (a b : Interval n) (h : (narrow a b).isBottom = false) :
    (narrow a b).val.lb = if a.val.lb = intMin n then b.val.lb else a.val.lb := by
  simp only [narrow]
  rw [Raw.narrow_of_not_isBottom h]

/-- The same for the upper bound. -/
theorem narrow_ub (a b : Interval n) (h : (narrow a b).isBottom = false) :
    (narrow a b).val.ub = if a.val.ub = intMax n then b.val.ub else a.val.ub := by
  simp only [narrow]
  rw [Raw.narrow_of_not_isBottom h]

/-- **Narrowing loses no integer** that both arguments hold. -/
theorem gamma_narrow {a b : Interval n} {x : Int} (ha : gamma a x) (hb : gamma b x) :
    gamma (narrow a b) x :=
  gamma_mono (meet_leq_narrow a b) x ((gamma_meet_iff a b x).mpr ⟨ha, hb⟩)

/-- **Each narrowing change raises `rank`**: narrowing changes an interval
only by making one or both infinite bounds finite or by reaching bottom. -/
theorem narrow_stable (a b : Interval n) (h : narrow a b ≠ a) : rank a < rank (narrow a b) := by
  cases ha : a.isBottom
  · cases hr : (narrow a b).isBottom
    · have hlb := le_boundRank (new := (narrow a b).val.lb) (old := a.val.lb) (limit := intMin n) (by
        rw [narrow_lb a b hr]
        split <;> rename_i hm
        · exact Or.inl hm
        · exact Or.inr rfl)
      have hub := le_boundRank (new := (narrow a b).val.ub) (old := a.val.ub) (limit := intMax n) (by
        rw [narrow_ub a b hr]
        split <;> rename_i hm
        · exact Or.inl hm
        · exact Or.inr rfl)
      simp only [rank, ha, hr, Bool.false_eq_true, ↓reduceIte]
      rcases lb_ne_or_ub_ne h with hne | hne
      · have := hlb.2 hne
        omega
      · have := hub.2 hne
        omega
    · simp only [rank, ha, hr, Bool.false_eq_true, ↓reduceIte]
      split <;> split <;> omega
  · -- Narrowing bottom gives bottom, which `h` excludes.
    exact absurd (by
      rw [(isBottom_iff a).mp ha]
      exact leq_antisymm (narrow_leq_left bottom b) (bottom_leq _)) h

/-! ## Stabilization

The step theorems above say each change moves `rank`. What an analysis
loop needs is the sequence statement: feed each result back as the left
argument, against any sequence of right arguments at all, and the
intervals eventually stop changing. A quiet step alone doesn't show it,
since the next right argument can move the interval again; what shows it
is that there are only so many changes to make. -/

/-- A sequence whose every change lowers a natural-number rank stabilizes,
however many steps change nothing. Induction on the rank the sequence
starts below: either it never changes, or the tail after its first change
starts below a smaller rank. -/
private theorem exists_stable_of_rank_drop {α : Type} {r : α → Nat} (k : Nat) (x : Nat → α)
    (hk : r (x 0) ≤ k) (hstep : ∀ i, x (i + 1) = x i ∨ r (x (i + 1)) < r (x i)) :
    ∃ N, ∀ i, N ≤ i → x i = x N := by
  have hconst : ∀ x : Nat → α, (∀ i, x (i + 1) = x i) → ∃ N, ∀ i, N ≤ i → x i = x N := by
    intro x h
    have : ∀ i, x i = x 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => exact (h i).trans ih
    exact ⟨0, fun i _ => this i⟩
  have hmono : ∀ (x : Nat → α), (∀ i, x (i + 1) = x i ∨ r (x (i + 1)) < r (x i)) →
      ∀ j, r (x j) ≤ r (x 0) := by
    intro x hstep j
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      rcases hstep j with h | h
      · rw [h]; exact ih
      · omega
  induction k generalizing x with
  | zero =>
    apply hconst
    intro i
    rcases hstep i with h | h
    · exact h
    · have := hmono x hstep i
      omega
  | succ k ih =>
    by_cases hchange : ∃ i, x (i + 1) ≠ x i
    · obtain ⟨i, hi⟩ := hchange
      have hdrop : r (x (i + 1)) < r (x i) := by
        rcases hstep i with h | h
        · exact absurd h hi
        · exact h
      obtain ⟨N, hN⟩ := ih (fun j => x (i + 1 + j)) (by
        have := hmono x hstep i
        simp only [Nat.add_zero]
        omega) (fun j => by
        have h := hstep (i + 1 + j)
        have e : i + 1 + (j + 1) = (i + 1 + j) + 1 := by omega
        rw [e]
        exact h)
      refine ⟨i + 1 + N, fun j hj => ?_⟩
      have h := hN (j - (i + 1)) (by omega)
      have e1 : i + 1 + (j - (i + 1)) = j := by omega
      rw [e1] at h
      exact h
    · apply hconst
      intro i
      by_cases h : x (i + 1) = x i
      · exact h
      · exact absurd ⟨i, h⟩ hchange

private theorem rank_le_three (a : Interval n) : rank a ≤ 3 := by
  simp only [rank]
  split
  · exact Nat.le_refl 3
  · split <;> split <;> omega

/-- **Widening stabilizes every sequence**: if each interval widens the
one before it by the next term of any sequence `y`, the intervals
eventually stop changing. Intervals of a fixed width are finite in
number, so some chain must stop anyway, but that observation is useless
on its own — raising an upper bound one integer at a time runs through
`2^n` intervals. Widening stops because `rank` is at most three and each
change lowers it. -/
theorem widen_stabilizes {x y : Nat → Interval n}
    (h : ∀ i, x (i + 1) = widen (x i) (y (i + 1))) : ∃ N, ∀ i, N ≤ i → x i = x N :=
  exists_stable_of_rank_drop (rank (x 0)) x (Nat.le_refl _) fun i => by
    by_cases h' : x (i + 1) = x i
    · exact Or.inl h'
    · right
      rw [h i] at h' ⊢
      exact widen_stable _ _ h'

/-- **Narrowing stabilizes every sequence** in the same sense, with the
rank running the other way: each change raises `rank`, and `rank` is at
most three. -/
theorem narrow_stabilizes {x y : Nat → Interval n}
    (h : ∀ i, x (i + 1) = narrow (x i) (y (i + 1))) : ∃ N, ∀ i, N ≤ i → x i = x N :=
  exists_stable_of_rank_drop (r := fun a => 3 - rank a) 3 x (by
    have := rank_le_three (x 0)
    omega) fun i => by
    by_cases h' : x (i + 1) = x i
    · exact Or.inl h'
    · right
      rw [h i] at h' ⊢
      have hlt := narrow_stable _ _ h'
      have := rank_le_three (narrow (x i) (y (i + 1)))
      omega

end LeanSparta.Interval
