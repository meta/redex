/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Interval.Basic

/-!
# Addition of intervals

`IntervalDomain`'s `operator+=`, `operator+` and `operator+=(Num)`, and the
private `clamped_add` they use. Bottom absorbs addition. For non-bottom
operands, a bound of the sum is infinite when that bound of either operand
is; otherwise it is the clamped sum of the two bounds. A sum of lower bounds
at or below `MIN` becomes `MIN`, which as a lower bound is -infinity; one
above `MAX` becomes `MAX`, an ordinary lower bound for the integers from
`MAX` up. Likewise a sum of upper bounds at or above `MAX` becomes
+infinity, and one below `MIN` becomes the ordinary upper bound `MIN`. This
is how the class comment of the header says such intervals extend to
infinity.

What is proven, for every positive width `n` and all intervals the public
interface can produce:
- each step of `clamped_add` that runs, under the guard that leads to it,
  gives the integer result, so none leaves the range of `Num`
  (`toInt_intMax_sub_of_pos`, `toInt_intMin_sub_of_neg`,
  `toInt_add_of_not_clamped`); and its result is the integer sum clamped
  to `[MIN, MAX]` (`clampedAdd_toInt`);
- addition is sound: the sum of an integer of `a` and one of `b` is an
  integer of `a + b` (`add_sound`);
- `a + b` is the smallest interval that holds all those sums (`add_sound`,
  `add_least`) — in one equation, the best abstraction of the sums
  (`add_eq_alpha`) — so addition is monotone (`add_leq_add`); and for
  non-bottom operands under the conditions of `add_exact`, `a + b` holds
  exactly those sums. Adding an interior value of `Num` is least in the
  same sense (`addNum_least`), and at two or more bits adding zero changes
  nothing (`addNum_zero`);
- the sum is bottom exactly when an operand is (`isBottom_add`), and
  `a + b = b + a` as representations (`add_comm`).

What clamping costs is also proven, each with its witness. Addition isn't
exact at any width (`not_forall_add_exact`): `low + low` is `low`, which
holds `MIN`, while the sums themselves are at most `2 * MIN`. It isn't
associative at two or more bits (`not_forall_add_assoc`), because clamping
forgets how far a sum went beyond `MAX`. And it isn't complete
(`not_forall_add_complete`): the best intervals for `{MIN}` and `{MAX}`
add to top, while the two sets have the one sum `-1`.

For `Num` narrower than `int`, the C++ computes `MAX - a`, `MIN - a` and
`a + b` in `int` after promotion; it compares the two differences in `int`
and converts only the returned sum back to `Num`. That gives the values
computed here in `Num`, since the three lemmas before `clampedAdd_toInt`
show that, under the guards that lead to them, none of the three leaves the
range of `Num`.
-/

namespace LeanSparta.Interval

open BitVec

/-- `clamped_add(a, b)`, as written in the header:
```
if (a > 0 && b > MAX - a) return MAX;
if (a < 0 && b < MIN - a) return MIN;
return a + b;
```
Each subtraction runs only when its guard's first test passed, which is what
the overflow lemmas below rely on. -/
def clampedAdd {n : Nat} (a b : BitVec n) : BitVec n :=
  if (0#n).slt a && (intMax n - a).slt b then intMax n
  else if a.slt 0#n && b.slt (intMin n - a) then intMin n
  else a + b

variable {n : Nat} [NeZero n]

omit [NeZero n] in
/-- `MAX - a`, which `clamped_add` computes only when `a > 0`, does not
overflow. -/
theorem toInt_intMax_sub_of_pos {a : BitVec n} (ha : 0 < a.toInt) :
    (intMax n - a).toInt = (intMax n).toInt - a.toInt := by
  have := toInt_le_two_pow_sub_one a
  apply toInt_sub_of_range <;> rw [toInt_intMax] <;> omega

/-- `MIN - a`, which `clamped_add` computes only when `a < 0`, does not
overflow. -/
theorem toInt_intMin_sub_of_neg {a : BitVec n} (ha : a.toInt < 0) :
    (intMin n - a).toInt = (intMin n).toInt - a.toInt := by
  have := le_toInt a
  apply toInt_sub_of_range <;> rw [toInt_intMin'] <;> omega

/-- The final `a + b` of `clamped_add`, reached when neither guard holds,
does not overflow. -/
theorem toInt_add_of_not_clamped {a b : BitVec n}
    (hMax : ¬(0 < a.toInt ∧ (intMax n - a).toInt < b.toInt))
    (hMin : ¬(a.toInt < 0 ∧ b.toInt < (intMin n - a).toInt)) :
    (a + b).toInt = a.toInt + b.toInt := by
  have := le_toInt a
  have := toInt_le_two_pow_sub_one a
  have := le_toInt b
  have := toInt_le_two_pow_sub_one b
  apply toInt_add_of_range
  · -- Only a negative `a` can take the sum below `MIN`, and then the second
    -- guard failed.
    by_cases ha : a.toInt < 0
    · have := toInt_intMin_sub_of_neg ha
      rw [toInt_intMin'] at this
      omega
    · omega
  · -- Only a positive `a` can take the sum above `MAX`, and then the first
    -- guard failed.
    by_cases ha : 0 < a.toInt
    · have := toInt_intMax_sub_of_pos ha
      rw [toInt_intMax] at this
      omega
    · omega

/-- `clamped_add` is the integer sum, clamped to `[MIN, MAX]`. -/
theorem clampedAdd_toInt (a b : BitVec n) :
    (clampedAdd a b).toInt = max (intMin n).toInt (min (intMax n).toInt (a.toInt + b.toInt)) := by
  have := toInt_intMin' (n := n)
  have := toInt_intMax (w := n)
  have := le_toInt a
  have := toInt_le_two_pow_sub_one a
  have := le_toInt b
  have := toInt_le_two_pow_sub_one b
  have hMaxSub := @toInt_intMax_sub_of_pos n a
  have hMinSub := @toInt_intMin_sub_of_neg n _ a
  unfold clampedAdd
  simp only [Bool.and_eq_true, slt_iff_toInt_lt, toInt_zero]
  split <;> rename_i hMax
  · have := hMaxSub hMax.1
    omega
  · split <;> rename_i hMin
    · have := hMinSub hMin.1
      omega
    · rw [toInt_add_of_not_clamped hMax hMin]
      omega

theorem clampedAdd_comm (a b : BitVec n) : clampedAdd a b = clampedAdd b a := by
  rw [← toInt_inj, clampedAdd_toInt, clampedAdd_toInt, Int.add_comm]

namespace Raw

/-- `operator+=(that)`, as written in the header:
```
if (that.is_bottom()) {
  set_to_bottom();
} else if (!is_bottom()) {
  m_lb = m_lb == MIN || that.m_lb == MIN ? MIN : clamped_add(m_lb, that.m_lb);
  m_ub = m_ub == MAX || that.m_ub == MAX ? MAX : clamped_add(m_ub, that.m_ub);
}
```
-/
def add (a b : Raw n) : Raw n :=
  if b.isBottom then bottom
  else if a.isBottom then a
  else
    ⟨if a.lb = intMin n ∨ b.lb = intMin n then intMin n else clampedAdd a.lb b.lb,
      if a.ub = intMax n ∨ b.ub = intMax n then intMax n else clampedAdd a.ub b.ub⟩

/-- The lower bound of a sum of non-bottom values, as an integer: `MIN`
when either lower bound is `MIN`, else the clamped sum. -/
theorem add_lb_toInt {a b : Raw n} (ha : a.isBottom = false) (hb : b.isBottom = false) :
    (a.add b).lb.toInt =
      if a.lb.toInt = -2 ^ (n - 1) ∨ b.lb.toInt = -2 ^ (n - 1) then -2 ^ (n - 1)
      else max (-2 ^ (n - 1)) (min (2 ^ (n - 1) - 1) (a.lb.toInt + b.lb.toInt)) := by
  simp only [add, ha, hb, Bool.false_eq_true, ↓reduceIte]
  split <;> rename_i h
  · rw [eq_intMin_iff_toInt, eq_intMin_iff_toInt] at h
    rw [ite_eq_left h]
    exact toInt_intMin'
  · rw [eq_intMin_iff_toInt, eq_intMin_iff_toInt] at h
    rw [ite_eq_right h, clampedAdd_toInt, toInt_intMin', toInt_intMax]

/-- The upper bound of a sum of non-bottom values, as an integer: `MAX`
when either upper bound is `MAX`, else the clamped sum. -/
theorem add_ub_toInt {a b : Raw n} (ha : a.isBottom = false) (hb : b.isBottom = false) :
    (a.add b).ub.toInt =
      if a.ub.toInt = 2 ^ (n - 1) - 1 ∨ b.ub.toInt = 2 ^ (n - 1) - 1 then 2 ^ (n - 1) - 1
      else max (-2 ^ (n - 1)) (min (2 ^ (n - 1) - 1) (a.ub.toInt + b.ub.toInt)) := by
  simp only [add, ha, hb, Bool.false_eq_true, ↓reduceIte]
  split <;> rename_i h
  · rw [eq_intMax_iff_toInt, eq_intMax_iff_toInt] at h
    rw [ite_eq_left h]
    exact toInt_intMax
  · rw [eq_intMax_iff_toInt, eq_intMax_iff_toInt] at h
    rw [ite_eq_right h, clampedAdd_toInt, toInt_intMin', toInt_intMax]

omit [NeZero n] in
theorem add_of_isBottom_right (a : Raw n) {b : Raw n} (hb : b.isBottom = true) :
    a.add b = bottom := by
  simp [add, hb]

omit [NeZero n] in
theorem add_of_isBottom_left {a : Raw n} (b : Raw n) (ha : a.isBottom = true) :
    a.add b = if b.isBottom then bottom else a := by
  simp [add, ha]

/-- The sum of non-bottom values is not bottom: clamping and moving a bound
to infinity both keep the bounds in order. -/
theorem not_isBottom_add {a b : Raw n} (ha : a.isBottom = false) (hb : b.isBottom = false) :
    (a.add b).isBottom = false := by
  apply not_isBottom_iff_toInt.mpr
  have := a.bounds
  have := b.bounds
  have := not_isBottom_iff_toInt.mp ha
  have := not_isBottom_iff_toInt.mp hb
  have hlb := add_lb_toInt ha hb
  have hub := add_ub_toInt ha hb
  split at hlb <;> split at hub <;> omega

/-- Addition keeps `WF`. It needs nothing of `b`: a `b` whose bounds are out
of order is bottom and gives `bottom`. -/
theorem WF_add {a : Raw n} (b : Raw n) (ha : a.WF) : (a.add b).WF := by
  cases hb : b.isBottom
  · cases habot : a.isBottom
    · exact WF_of_toInt_le (not_isBottom_iff_toInt.mp (not_isBottom_add habot hb))
    · rw [add_of_isBottom_left b habot, hb]
      exact ha
  · rw [add_of_isBottom_right a hb]
    exact WF_bottom

end Raw

/-- The result of `operator+(that)`, and the bounds `operator+=(that)`
stores: the C++ copies or mutates, here one function gives both. -/
def add (a b : Interval n) : Interval n := ⟨a.val.add b.val, Raw.WF_add b.val a.property⟩

/-- `operator+=(Num b)`, which the header writes as `*this += {b, b}`. Since
a lower bound of `MIN` is -infinity, `{MIN, MIN}` stands for every integer up
to `MIN`, and `{MAX, MAX}` for every integer from `MAX` up. So for 8 bits,
`[1, 1] += MIN` gives `[-inf, -127]` and `[1, 1] += MAX` gives `[127, +inf]`:
sound (`addNum_sound`), but each holds more than the one sum. -/
def addNum (a : Interval n) (k : BitVec n) : Interval n :=
  add a ⟨⟨k, k⟩, Raw.WF_mk_self k⟩

/-! ## Bottom and commutativity -/

theorem add_bottom_left (a : Interval n) : add bottom a = bottom := by
  apply Subtype.ext
  show Raw.bottom.add a.val = Raw.bottom
  rw [Raw.add_of_isBottom_left a.val Raw.isBottom_bottom]
  split <;> rfl

theorem add_bottom_right (a : Interval n) : add a bottom = bottom := by
  apply Subtype.ext
  show a.val.add Raw.bottom = Raw.bottom
  exact Raw.add_of_isBottom_right a.val Raw.isBottom_bottom

/-- **The sum is bottom exactly when an operand is.** -/
theorem isBottom_add (a b : Interval n) : (add a b).isBottom = (a.isBottom || b.isBottom) := by
  cases ha : a.isBottom <;> cases hb : b.isBottom
  · exact Raw.not_isBottom_add ha hb
  · rw [(isBottom_iff b).mp hb, add_bottom_right]
    exact Raw.isBottom_bottom
  · rw [(isBottom_iff a).mp ha, add_bottom_left]
    exact Raw.isBottom_bottom
  · rw [(isBottom_iff a).mp ha, add_bottom_left]
    exact Raw.isBottom_bottom

theorem isBottom_addNum (a : Interval n) (k : BitVec n) : (addNum a k).isBottom = a.isBottom := by
  have hk : Raw.isBottom ⟨k, k⟩ = false := Raw.not_isBottom_iff_toInt.mpr (Int.le_refl _)
  rw [addNum, isBottom_add]
  simp only [isBottom, hk, Bool.or_false]

theorem addNum_bottom (k : BitVec n) : addNum bottom k = bottom :=
  add_bottom_left _

/-- **Addition is commutative**, as representations: `a + b` and `b + a`
store the same two bounds. -/
theorem add_comm (a b : Interval n) : add a b = add b a := by
  cases ha : a.isBottom
  · cases hb : b.isBottom
    · apply Subtype.ext
      show a.val.add b.val = b.val.add a.val
      have ha : a.val.isBottom = false := ha
      have hb : b.val.isBottom = false := hb
      simp only [Raw.add, ha, hb, Bool.false_eq_true, ↓reduceIte, clampedAdd_comm a.val.lb,
        clampedAdd_comm a.val.ub, _root_.or_comm]
    · rw [(isBottom_iff b).mp hb, add_bottom_left, add_bottom_right]
  · rw [(isBottom_iff a).mp ha, add_bottom_left, add_bottom_right]

/-! ## Soundness -/

/-- **Addition is sound**: the sum of an integer of `a` and an integer of
`b` is an integer of `add a b`. -/
theorem add_sound (a b : Interval n) {x y : Int} (hx : gamma a x) (hy : gamma b y) :
    gamma (add a b) (x + y) := by
  have ha := hx.1
  have hb := hy.1
  simp only [gamma, Raw.gamma_iff_toInt] at hx hy ⊢
  have := a.val.bounds
  have := b.val.bounds
  simp only [add]
  refine ⟨Raw.not_isBottom_iff_toInt.mp (Raw.not_isBottom_add ha hb), ?_, ?_⟩
  · -- The lower bound is infinite, or the clamped sum of lower bounds that
    -- `x` and `y` each respect.
    have h := Raw.add_lb_toInt ha hb
    split at h <;> omega
  · -- The upper bound, likewise.
    have h := Raw.add_ub_toInt ha hb
    split at h <;> omega

/-- `operator+=(Num)` is sound. -/
theorem addNum_sound (a : Interval n) (k : BitVec n) {x : Int} (hx : gamma a x) :
    gamma (addNum a k) (x + k.toInt) := by
  apply add_sound a _ hx
  simp only [gamma, Raw.gamma_iff_toInt]
  omega

/-! ## Precision -/

/-- **Addition is the most precise interval possible**: every interval that
describes all sums of an integer of `a` and an integer of `b` lies above
`add a b`. -/
theorem add_least (a b c : Interval n)
    (h : ∀ x y, gamma a x → gamma b y → gamma c (x + y)) : leq (add a b) c = true := by
  cases ha : a.isBottom
  · cases hb : b.isBottom
    · have := two_pow_pos (n := n)
      have := a.val.bounds
      have := b.val.bounds
      have := c.val.bounds
      have := Raw.not_isBottom_iff_toInt.mp ha
      have := Raw.not_isBottom_iff_toInt.mp hb
      simp only [gamma, Raw.gamma_iff_toInt] at h
      -- Below, `-2 ^ (n - 1)` is the integer value of `MIN` and
      -- `2 ^ (n - 1) - 1` that of `MAX`. `c` holds the sum of the lower
      -- bounds and the sum of the upper bounds.
      have lows : c.val.lb.toInt = -2 ^ (n - 1) ∨ c.val.lb.toInt ≤ a.val.lb.toInt + b.val.lb.toInt :=
        (h a.val.lb.toInt b.val.lb.toInt (by omega) (by omega)).2.1
      have highs : c.val.ub.toInt = 2 ^ (n - 1) - 1 ∨ a.val.ub.toInt + b.val.ub.toInt ≤ c.val.ub.toInt :=
        (h a.val.ub.toInt b.val.ub.toInt (by omega) (by omega)).2.2
      have lower : c.val.lb.toInt ≤ (a.val.add b.val).lb.toInt := by
        rw [Raw.add_lb_toInt ha hb]
        by_cases infinite : a.val.lb.toInt = -2 ^ (n - 1) ∨ b.val.lb.toInt = -2 ^ (n - 1)
        · rw [ite_eq_left infinite]
          -- Pair an integer of the infinite side with the other operand's
          -- upper bound so that the two sum to `2 * MIN - 1`. That sum is
          -- below `MIN`, so `c`, which holds it, has an infinite lower bound.
          rcases infinite with hm | hm
          · have := (h (2 * -2 ^ (n - 1) - 1 - b.val.ub.toInt) b.val.ub.toInt
              (by omega) (by omega)).2.1
            omega
          · have := (h a.val.ub.toInt (2 * -2 ^ (n - 1) - 1 - a.val.ub.toInt)
              (by omega) (by omega)).2.1
            omega
        · rw [ite_eq_right infinite]
          omega
      have upper : (a.val.add b.val).ub.toInt ≤ c.val.ub.toInt := by
        rw [Raw.add_ub_toInt ha hb]
        by_cases infinite : a.val.ub.toInt = 2 ^ (n - 1) - 1 ∨ b.val.ub.toInt = 2 ^ (n - 1) - 1
        · rw [ite_eq_left infinite]
          -- Likewise with a sum of `2 * MAX + 1`, above `MAX`.
          rcases infinite with hm | hm
          · have := (h (2 * (2 ^ (n - 1) - 1) + 1 - b.val.lb.toInt) b.val.lb.toInt
              (by omega) (by omega)).2.2
            omega
          · have := (h a.val.lb.toInt (2 * (2 ^ (n - 1) - 1) + 1 - a.val.lb.toInt)
              (by omega) (by omega)).2.2
            omega
        · rw [ite_eq_right infinite]
          omega
      exact Raw.leq_iff_toInt.mpr (Or.inr ⟨lower, upper⟩)
    · rw [(isBottom_iff b).mp hb, add_bottom_right]
      exact bottom_leq c
  · rw [(isBottom_iff a).mp ha, add_bottom_left]
    exact bottom_leq c

/-- **Addition is monotone**: larger operands give a larger sum. -/
theorem add_leq_add {a b c d : Interval n} (hac : leq a c = true) (hbd : leq b d = true) :
    leq (add a b) (add c d) = true :=
  add_least a b (add c d) fun _ _ hx hy =>
    add_sound c d ((leq_iff a c).mp hac _ hx) ((leq_iff b d).mp hbd _ hy)

/-- **Addition is exact away from the boundary**: for non-bottom `a` and
`b` whose finite lower bounds add up to more than `MIN` and at most `MAX`,
and whose finite upper bounds add up to at least `MIN` and less than `MAX`,
`add a b` describes exactly the sums of an integer of `a` and an integer of
`b`. A finite sum of lower bounds equal to `MIN` is stored unclamped but
then reads as -infinity, and one above `MAX` is clamped to `MAX`; likewise
for the upper bounds. -/
theorem add_exact (a b : Interval n) (ha : a.isBottom = false) (hb : b.isBottom = false)
    (hlb : a.val.lb ≠ intMin n → b.val.lb ≠ intMin n →
      (intMin n).toInt < a.val.lb.toInt + b.val.lb.toInt ∧
        a.val.lb.toInt + b.val.lb.toInt ≤ (intMax n).toInt)
    (hub : a.val.ub ≠ intMax n → b.val.ub ≠ intMax n →
      (intMin n).toInt ≤ a.val.ub.toInt + b.val.ub.toInt ∧
        a.val.ub.toInt + b.val.ub.toInt < (intMax n).toInt)
    (z : Int) :
    gamma (add a b) z ↔ ∃ x y, gamma a x ∧ gamma b y ∧ x + y = z := by
  constructor
  · intro hz
    have := a.val.bounds
    have := b.val.bounds
    have := Raw.not_isBottom_iff_toInt.mp ha
    have := Raw.not_isBottom_iff_toInt.mp hb
    rw [Ne, Ne, eq_intMin_iff_toInt, eq_intMin_iff_toInt, toInt_intMin', toInt_intMax] at hlb
    rw [Ne, Ne, eq_intMax_iff_toInt, eq_intMax_iff_toInt, toInt_intMin', toInt_intMax] at hub
    simp only [gamma, add, Raw.gamma_iff_toInt] at hz ⊢
    -- Away from the boundary, `z` lies between the sums of finite bounds.
    have zlow : (a.val.lb.toInt = -2 ^ (n - 1) ∨ b.val.lb.toInt = -2 ^ (n - 1)) ∨
        a.val.lb.toInt + b.val.lb.toInt ≤ z := by
      have := hz.2.1
      have h := Raw.add_lb_toInt ha hb
      split at h <;> omega
    have zhigh : (a.val.ub.toInt = 2 ^ (n - 1) - 1 ∨ b.val.ub.toInt = 2 ^ (n - 1) - 1) ∨
        z ≤ a.val.ub.toInt + b.val.ub.toInt := by
      have := hz.2.2
      have h := Raw.add_ub_toInt ha hb
      split at h <;> omega
    clear hz hlb hub
    -- Take for `x` the integer of `a` nearest to `z - b.ub`, and `y = z - x`.
    by_cases below : a.val.lb.toInt ≠ -2 ^ (n - 1) ∧ z - b.val.ub.toInt < a.val.lb.toInt
    · exact ⟨a.val.lb.toInt, z - a.val.lb.toInt, by omega, by omega, by omega⟩
    · by_cases above : a.val.ub.toInt ≠ 2 ^ (n - 1) - 1 ∧ a.val.ub.toInt < z - b.val.ub.toInt
      · exact ⟨a.val.ub.toInt, z - a.val.ub.toInt, by omega, by omega, by omega⟩
      · exact ⟨z - b.val.ub.toInt, b.val.ub.toInt, by omega, by omega, by omega⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact add_sound a b hx hy

/-! ## Addition as the best interval -/

/-- **Addition is the best transformer**: `add a b` is `alpha` of the sums
of an integer of `a` and an integer of `b`. This is soundness and
leastness in one equation, and it is the textbook's statement. Away from
the boundary `add_exact` says more, that the interval holds no integer
besides those sums; at the boundary it can hold some
(`not_forall_add_exact`). -/
theorem add_eq_alpha (a b : Interval n) :
    add a b = alpha (fun z => ∃ x y, gamma a x ∧ gamma b y ∧ x + y = z) :=
  leq_antisymm
    (add_least a b _ fun x y hx hy => gamma_alpha _ ⟨x, y, hx, hy, rfl⟩)
    ((alpha_leq_iff _ (add a b)).mpr fun _ h => by
      obtain ⟨x, y, hx, hy, rfl⟩ := h
      exact add_sound a b hx hy)

/-- **Adding an interior value gives the smallest interval holding the
sums.** For `MIN` or `MAX` this can fail, because `addNum` adds the stored
pair `{k, k}`, which is infinite on one side there; with neither bound of
`{k, k}` infinite, that pair holds `k` alone. One bit has no interior
value, since its two values are `MIN` and `MAX`. -/
theorem addNum_least (a : Interval n) (k : BitVec n) (hmin : k ≠ intMin n)
    (hmax : k ≠ intMax n) (c : Interval n) (h : ∀ x, gamma a x → gamma c (x + k.toInt)) :
    leq (addNum a k) c = true := by
  apply add_least a _ c
  intro x y hx hy
  have hyk : y = k.toInt := by
    simp only [gamma, Raw.gamma_iff_toInt] at hy
    have := mt eq_intMin_iff_toInt.mpr hmin
    have := mt eq_intMax_iff_toInt.mpr hmax
    omega
  rw [hyk]
  exact h x hx

/-- At two or more bits, `MAX` is at least `1`. -/
private theorem two_le_two_pow (hn : 2 ≤ n) : (2 : Int) ≤ 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h : (0 : Int) < 2 ^ m := Int.pow_pos (by decide)
  simp only [show m + 2 - 1 = m + 1 from by omega, Int.pow_succ]
  omega

/-- **Adding zero changes nothing, at two or more bits.** The bound is
sharp: at one bit `0` is `MAX`, so `{0, 0}` is `[0, +inf]`, and adding
it to `low` gives top. -/
theorem addNum_zero (a : Interval n) (hn : 2 ≤ n) : addNum a 0 = a := by
  have hM := two_le_two_pow hn
  have hmin : (0 : BitVec n) ≠ intMin n := by
    rw [Ne, eq_intMin_iff_toInt]
    simp
    omega
  have hmax : (0 : BitVec n) ≠ intMax n := by
    rw [Ne, eq_intMax_iff_toInt]
    simp
    omega
  apply leq_antisymm
  · refine addNum_least a 0 hmin hmax a fun x hx => ?_
    simpa using hx
  · refine (leq_iff a (addNum a 0)).mpr fun x hx => ?_
    have h := addNum_sound a 0 hx
    simpa using h

/-! ## What clamping costs

Addition gives the best interval, but the best interval is not always the
set of sums, and clamping breaks three laws one might hope for. Each is a
theorem here, with its witness, rather than a remark: a reader can see
exactly where precision goes, and a later proof cannot quietly assume the
law anyway. -/

private theorem isBottom_low : (low : Interval n).isBottom = false :=
  Raw.not_isBottom_iff_toInt.mpr (Int.le_refl _)

private theorem isBottom_high : (high : Interval n).isBottom = false :=
  Raw.not_isBottom_iff_toInt.mpr (Int.le_refl _)

/-- Clamping brings `low + low` back to `low`, however far below `MIN` the
sums themselves go. -/
private theorem add_low_low : add (low : Interval n) low = low := by
  apply Subtype.ext
  rw [Raw.ext_iff_toInt]
  have hlb := Raw.add_lb_toInt (isBottom_low (n := n)) (isBottom_low (n := n))
  have hub := Raw.add_ub_toInt (isBottom_low (n := n)) (isBottom_low (n := n))
  have := two_pow_pos (n := n)
  simp only [add, low, toInt_intMin'] at hlb hub ⊢
  split at hlb <;> split at hub <;> omega

private theorem add_high_high : add (high : Interval n) high = high := by
  apply Subtype.ext
  rw [Raw.ext_iff_toInt]
  have hlb := Raw.add_lb_toInt (isBottom_high (n := n)) (isBottom_high (n := n))
  have hub := Raw.add_ub_toInt (isBottom_high (n := n)) (isBottom_high (n := n))
  have := two_pow_pos (n := n)
  simp only [add, high, toInt_intMax] at hlb hub ⊢
  split at hlb <;> split at hub <;> omega

private theorem add_low_high : add (low : Interval n) high = top := by
  apply Subtype.ext
  rw [Raw.ext_iff_toInt]
  have hlb := Raw.add_lb_toInt (isBottom_low (n := n)) (isBottom_high (n := n))
  have hub := Raw.add_ub_toInt (isBottom_low (n := n)) (isBottom_high (n := n))
  have := two_pow_pos (n := n)
  simp only [add, low, high, top, Raw.top, toInt_intMin', toInt_intMax] at hlb hub ⊢
  simp only [true_or, or_true, ↓reduceIte] at hlb hub
  omega

/-- **Addition isn't exact, at any width**: an integer of a sum need not be
a sum of integers of the operands. `low + low` is `low`, which holds
`MIN`, while two integers at or below `MIN` sum to at most `2 * MIN`.
`add_exact` gives conditions away from the boundary under which no such
integer appears. -/
theorem not_forall_add_exact :
    ¬ ∀ (a b : Interval n) (z : Int),
      gamma (add a b) z → ∃ x y, gamma a x ∧ gamma b y ∧ x + y = z := by
  intro h
  have hM := two_pow_pos (n := n)
  obtain ⟨x, y, hx, hy, hxy⟩ := h low low (intMin n).toInt (by
    rw [add_low_low, gamma_low]
    exact Int.le_refl _)
  rw [gamma_low, toInt_intMin'] at hx hy
  rw [toInt_intMin'] at hxy
  omega

/-- **Addition isn't associative, at two or more bits**, because clamping
forgets how far a sum went beyond `MAX`. With `c` the interval holding
`-1` alone, `(high + high) + c` first clamps back to `high` and then
reaches `MAX - 1`, while `high + (high + c)` clamps at the last step and
stays `high`. One bit really is different: there addition is join on the
non-bottom intervals, with bottom absorbing, and both sides agree. -/
theorem not_forall_add_assoc (hn : 2 ≤ n) :
    ¬ ∀ a b c : Interval n, add (add a b) c = add a (add b c) := by
  intro h
  have hM := two_le_two_pow hn
  -- `{-1, -1}` as a stored pair, which needs no constructor: at two or
  -- more bits `-1` is interior, so this interval holds `-1` alone.
  let c : Interval n := ⟨⟨allOnes n, allOnes n⟩, Raw.WF_mk_self _⟩
  have hclb : c.val.lb.toInt = -1 := by simp [c, toInt_allOnes, Nat.pos_of_neZero n]
  have hc : c.isBottom = false := Raw.not_isBottom_iff_toInt.mpr (Int.le_refl _)
  have h1lb : (add high c).val.lb.toInt = 2 ^ (n - 1) - 2 := by
    have h1 := Raw.add_lb_toInt (isBottom_high (n := n)) hc
    simp only [add, high, toInt_intMax, hclb] at h1 ⊢
    split at h1 <;> omega
  have h1nb : (add high c).isBottom = false := by
    rw [isBottom_add, isBottom_high, hc]
    rfl
  have h2lb : (add high (add high c)).val.lb.toInt = 2 ^ (n - 1) - 1 := by
    have h2 := Raw.add_lb_toInt (isBottom_high (n := n)) h1nb
    have hhighlb : (high : Interval n).val.lb.toInt = 2 ^ (n - 1) - 1 := toInt_intMax
    show (high.val.add (add high c).val).lb.toInt = 2 ^ (n - 1) - 1
    simp only [hhighlb, h1lb] at h2
    split at h2 <;> omega
  have key := congrArg (fun a : Interval n => a.val.lb.toInt) (h high high c)
  rw [add_high_high, h1lb, h2lb] at key
  omega

/-- The best interval for `{MIN}` alone is `low`: no interval holds `MIN`
without holding everything below it. -/
private theorem alpha_intMin : alpha (fun x => x = (intMin n).toInt) = (low : Interval n) := by
  have hle : leq (alpha (fun x => x = (intMin n).toInt)) (low : Interval n) = true := by
    refine (alpha_leq_iff _ low).mpr fun x hx => ?_
    rw [hx, gamma_low]
    exact Int.le_refl _
  have hmem : gamma (alpha (fun x => x = (intMin n).toInt) : Interval n) (intMin n).toInt :=
    gamma_alpha _ rfl
  apply Subtype.ext
  rw [Raw.ext_iff_toInt]
  have := (alpha (fun x => x = (intMin n).toInt) : Interval n).val.bounds
  rw [leq_iff_toInt] at hle
  simp only [gamma, Raw.gamma_iff_toInt, low, toInt_intMin'] at hmem hle ⊢
  omega

private theorem alpha_intMax : alpha (fun x => x = (intMax n).toInt) = (high : Interval n) := by
  have hle : leq (alpha (fun x => x = (intMax n).toInt)) (high : Interval n) = true := by
    refine (alpha_leq_iff _ high).mpr fun x hx => ?_
    rw [hx, gamma_high]
    exact Int.le_refl _
  have hmem : gamma (alpha (fun x => x = (intMax n).toInt) : Interval n) (intMax n).toInt :=
    gamma_alpha _ rfl
  apply Subtype.ext
  rw [Raw.ext_iff_toInt]
  have := (alpha (fun x => x = (intMax n).toInt) : Interval n).val.bounds
  rw [leq_iff_toInt] at hle
  simp only [gamma, Raw.gamma_iff_toInt, high, toInt_intMax] at hmem hle ⊢
  omega

/-- **Addition isn't complete**: adding the best intervals for two sets can
give more than the best interval for their sums. The best interval holding
`MIN` is `low`, and `MAX` gives `high` the
same way, so the abstract sum of `{MIN}` and `{MAX}` is top. The sets
themselves have the one sum `-1`, whose best interval doesn't hold `0`.
Completeness would ask the two routes to agree for every pair of sets, and
that `MIN` and `MAX` also mean infinity is what breaks it here. -/
theorem not_forall_add_complete :
    ¬ ∀ S T : Int → Prop, add (alpha S : Interval n) (alpha T) =
      alpha (fun z => ∃ x y, S x ∧ T y ∧ x + y = z) := by
  intro h
  have hM := two_pow_pos (n := n)
  have key := h (fun x => x = (intMin n).toInt) (fun x => x = (intMax n).toInt)
  rw [alpha_intMin, alpha_intMax, add_low_high] at key
  -- The abstract side holds `0`. The concrete side lies below
  -- `[-inf, -1]`, since `-1` is its only sum, and that interval doesn't.
  have h0 : gamma (alpha (fun z => ∃ x y, x = (intMin n).toInt ∧
      y = (intMax n).toInt ∧ x + y = z) : Interval n) 0 := by
    rw [← key]
    exact gamma_top 0
  let c : Interval n := ⟨⟨intMin n, allOnes n⟩, Raw.WF_intMin_mk _⟩
  have hcub : c.val.ub.toInt = -1 := by simp [c, toInt_allOnes, Nat.pos_of_neZero n]
  have hle : leq (alpha (fun z => ∃ x y, x = (intMin n).toInt ∧
      y = (intMax n).toInt ∧ x + y = z)) c = true := by
    refine (alpha_leq_iff _ c).mpr ?_
    rintro z ⟨x, y, rfl, rfl, rfl⟩
    simp only [gamma, Raw.gamma_iff_toInt, c, toInt_intMin', toInt_intMax, hcub]
    omega
  have h0c := gamma_mono hle 0 h0
  simp only [gamma, Raw.gamma_iff_toInt, c, toInt_intMin', hcub] at h0c
  omega

end LeanSparta.Interval
