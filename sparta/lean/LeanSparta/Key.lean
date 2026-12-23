/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Bits

/-!
# Patricia-tree keys

Sparta's trees work on unsigned integers: `uint32_t` keys, or `size_t` for
pointer keys (`PatriciaTreeKeyTrait`). `PatriciaKey K` is such an integer
type: the operations the trees use, and a view of each key as a bit vector
of the type's width that the operations respect. The trees are written and
proven once for every `PatriciaKey`; `UInt32` and `UInt64` are instances.

`bit k j` is bit `j` of `k`. The lemmas at the end are the facts the tree
proofs use about branching bits, prefixes and masks, each reduced to the
bits of the keys involved.
-/

namespace LeanSparta

/-- An unsigned integer type that can key a Patricia tree. -/
class PatriciaKey (K : Type) extends AndOp K, XorOp K, Complement K, Add K, Sub K, LT K where
  zero : K
  one : K
  width : Nat
  toBitVec : K → BitVec width
  decEq : DecidableEq K
  decLt : ∀ a b : K, Decidable (a < b)
  toBitVec_inj : ∀ {a b : K}, toBitVec a = toBitVec b → a = b
  toBitVec_and : ∀ a b : K, toBitVec (a &&& b) = toBitVec a &&& toBitVec b
  toBitVec_xor : ∀ a b : K, toBitVec (a ^^^ b) = toBitVec a ^^^ toBitVec b
  toBitVec_not : ∀ a : K, toBitVec (~~~a) = ~~~toBitVec a
  toBitVec_add : ∀ a b : K, toBitVec (a + b) = toBitVec a + toBitVec b
  toBitVec_sub : ∀ a b : K, toBitVec (a - b) = toBitVec a - toBitVec b
  toBitVec_zero : toBitVec zero = 0#width
  toBitVec_one : toBitVec one = 1#width
  lt_iff : ∀ a b : K, a < b ↔ toBitVec a < toBitVec b

instance (priority := low) {K : Type} [PatriciaKey K] : DecidableEq K := PatriciaKey.decEq

instance (priority := low) {K : Type} [PatriciaKey K] (a b : K) : Decidable (a < b) :=
  PatriciaKey.decLt a b

instance (priority := low) {K : Type} [PatriciaKey K] : OfNat K 0 := ⟨PatriciaKey.zero⟩
instance (priority := low) {K : Type} [PatriciaKey K] : OfNat K 1 := ⟨PatriciaKey.one⟩

instance : PatriciaKey UInt32 where
  and := (· &&& ·)
  xor := (· ^^^ ·)
  complement := (~~~ ·)
  add := (· + ·)
  sub := (· - ·)
  lt := (· < ·)
  zero := 0
  one := 1
  width := 32
  toBitVec := UInt32.toBitVec
  decEq := inferInstance
  decLt := fun a b => inferInstanceAs (Decidable (a < b))
  toBitVec_inj := fun h => UInt32.toBitVec_inj.mp h
  toBitVec_and := fun _ _ => rfl
  toBitVec_xor := fun _ _ => rfl
  toBitVec_not := fun _ => rfl
  toBitVec_add := fun _ _ => rfl
  toBitVec_sub := fun _ _ => rfl
  toBitVec_zero := rfl
  toBitVec_one := rfl
  lt_iff := fun _ _ => Iff.rfl

instance : PatriciaKey UInt64 where
  and := (· &&& ·)
  xor := (· ^^^ ·)
  complement := (~~~ ·)
  add := (· + ·)
  sub := (· - ·)
  lt := (· < ·)
  zero := 0
  one := 1
  width := 64
  toBitVec := UInt64.toBitVec
  decEq := inferInstance
  decLt := fun a b => inferInstanceAs (Decidable (a < b))
  toBitVec_inj := fun h => UInt64.toBitVec_inj.mp h
  toBitVec_and := fun _ _ => rfl
  toBitVec_xor := fun _ _ => rfl
  toBitVec_not := fun _ => rfl
  toBitVec_add := fun _ _ => rfl
  toBitVec_sub := fun _ _ => rfl
  toBitVec_zero := rfl
  toBitVec_one := rfl
  lt_iff := fun _ _ => Iff.rfl

namespace PatriciaKey

variable {K : Type} [PatriciaKey K]

local notation "W" => @PatriciaKey.width K _

/-- Sparta's `get_lowest_bit`: the lowest set bit of `x`. -/
def lowBit (x : K) : K := x &&& (~~~x + 1)

/-- Every bit set; the prefix mask of a single key. -/
def allOnes : K := ~~~0

/-- Bit `j` of `k`. -/
def bit (k : K) (j : Nat) : Bool := (toBitVec k).getLsbD j

/-- `m` has the single bit `i`. -/
structure BitAt (m : K) (i : Nat) : Prop where
  lt : i < W
  eq : toBitVec m = BitVec.twoPow W i

/-- `m` has exactly one bit set: a branching bit. -/
def IsBit (m : K) : Prop := ∃ i, BitAt m i

/-- `M` has exactly the bits below `n`. -/
abbrev LowMask (M : K) (n : Nat) : Prop := ∀ j, bit M j = decide (j < n)

/-- `M` has exactly the bits below some `n`: `m - 1` for a branching bit `m`,
or `allOnes`. -/
def IsLowMask (M : K) : Prop := ∃ n, LowMask M n

/-! ## Bits -/

theorem eq_iff_bits {a b : K} : a = b ↔ ∀ j, bit a j = bit b j := by
  constructor
  · intro h j; rw [h]
  · intro h
    exact toBitVec_inj (BitVec.eq_of_getLsbD_eq fun j _ => h j)

@[simp] theorem bit_and (a b : K) (j : Nat) : bit (a &&& b) j = (bit a j && bit b j) := by
  simp [bit, toBitVec_and]

@[simp] theorem bit_xor (a b : K) (j : Nat) : bit (a ^^^ b) j = (bit a j ^^ bit b j) := by
  simp [bit, toBitVec_xor]

@[simp] theorem bit_zero (j : Nat) : bit (0 : K) j = false := by
  show (toBitVec zero).getLsbD j = false
  simp [toBitVec_zero]

/-- A non-zero key has a set bit. -/
theorem exists_set_bit {k : K} (h : k ≠ 0) : ∃ j, bit k j = true :=
  Bits.ne_zero_iff.mp fun h0 => h (toBitVec_inj (h0.trans toBitVec_zero.symm))

theorem bit_allOnes (j : Nat) : bit (allOnes : K) j = decide (j < W) := by
  show (toBitVec (~~~zero)).getLsbD j = _
  simp [toBitVec_not, toBitVec_zero]

theorem bit_ge {k : K} {j : Nat} (h : W ≤ j) : bit k j = false :=
  BitVec.getLsbD_of_ge _ _ h

theorem BitAt.bit_eq {m : K} {i : Nat} (h : BitAt m i) (j : Nat) :
    PatriciaKey.bit m j = decide (j = i) := by
  simp only [PatriciaKey.bit, h.eq, BitVec.getLsbD_twoPow, h.lt, decide_true, Bool.true_and,
    @eq_comm _ i j]

theorem BitAt.bit_sub_one {m : K} {i : Nat} (h : BitAt m i) (j : Nat) :
    PatriciaKey.bit (m - 1) j = decide (j < i) := by
  show (toBitVec (m - one)).getLsbD j = _
  rw [toBitVec_sub, toBitVec_one, h.eq, Bits.getLsbD_twoPow_sub_one h.lt]

theorem BitAt.lt_iff {m n : K} {i j : Nat} (hm : BitAt m i) (hn : BitAt n j) :
    m < n ↔ i < j := by
  rw [PatriciaKey.lt_iff, hm.eq, hn.eq]
  exact Bits.twoPow_lt_twoPow_iff hm.lt hn.lt

theorem BitAt.and_eq_zero_iff {m k : K} {i : Nat} (h : BitAt m i) :
    k &&& m = 0 ↔ bit k i = false := by
  rw [eq_iff_bits]
  simp only [bit_and, h.bit_eq, bit_zero]
  constructor
  · intro hk; simpa using hk i
  · intro hk j
    by_cases hj : j = i
    · subst hj; simp [hk]
    · simp [hj]

theorem IsBit.isLowMask {m : K} (h : IsBit m) : IsLowMask (m - 1) :=
  let ⟨i, hi⟩ := h
  ⟨i, hi.bit_sub_one⟩

theorem isLowMask_allOnes : IsLowMask (allOnes : K) := ⟨W, bit_allOnes⟩

theorem and_allOnes (k : K) : k &&& allOnes = k := by
  rw [eq_iff_bits]
  intro j
  rw [bit_and, bit_allOnes]
  by_cases hj : j < W
  · simp [hj]
  · simp [hj, bit_ge (k := k) (Nat.not_lt.mp hj)]

/-- Masking with a low mask: `k &&& M = p` says that `k` and `p` agree below
the mask's bound `n` and that `p` has no bit at `n` or above. -/
theorem and_lowMask_eq_iff {M k p : K} {n : Nat} (hM : LowMask M n) :
    k &&& M = p ↔ (∀ j, j < n → bit k j = bit p j) ∧ (∀ j, n ≤ j → bit p j = false) := by
  rw [eq_iff_bits]
  simp only [bit_and, hM]
  constructor
  · intro h
    refine ⟨fun j hj => by simpa [hj] using h j, fun j hj => ?_⟩
    have := h j
    simp [Nat.not_lt.mpr hj] at this
    exact this
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j < n
    · simp [hj, h1 j hj]
    · simp [hj, h2 j (by omega)]

/-- Keys that agree below a low mask's bound mask to the same key. -/
theorem and_lowMask_eq_and_of_agree {M k p : K} {n : Nat}
    (hM : LowMask M n) (h : ∀ j, j < n → bit k j = bit p j) :
    k &&& M = p &&& M := by
  rw [eq_iff_bits]
  intro j
  simp only [bit_and, hM]
  by_cases hj : j < n
  · simp [hj, h j hj]
  · simp [hj]

/-! ## Branching bits, prefixes and masks

These are the facts the tree proofs need, in the form they need them.
`M0` and `M1` are the prefix masks of two trees (`allOnes` for a leaf,
`m - 1` for a branch on `m`). -/

/-- The branching bit of two prefixes that differ under both masks is the
lowest bit where they differ, and it lies under both masks. -/
theorem branchingBit_spec {p0 p1 M0 M1 : K} {n0 n1 : Nat}
    (hM0 : LowMask M0 n0) (hM1 : LowMask M1 n1)
    (hd : (p0 ^^^ p1) &&& M0 &&& M1 ≠ 0) :
    ∃ t, BitAt (lowBit (p0 ^^^ p1)) t ∧ t < n0 ∧ t < n1 ∧
      bit p0 t ≠ bit p1 t ∧ ∀ j, j < t → bit p0 j = bit p1 j := by
  have hx : toBitVec (p0 ^^^ p1) ≠ 0#W := by
    intro h0
    apply hd
    rw [eq_iff_bits]
    intro j
    have : bit (p0 ^^^ p1) j = false := by
      show (toBitVec (p0 ^^^ p1)).getLsbD j = false
      rw [h0]; simp
    simp [bit_and, this]
  obtain ⟨t, ht⟩ := Bits.exists_lowestBit hx
  have hlow : BitAt (lowBit (p0 ^^^ p1)) t := by
    refine ⟨ht.lt, ?_⟩
    show toBitVec ((p0 ^^^ p1) &&& (~~~(p0 ^^^ p1) + one)) = _
    rw [toBitVec_and, toBitVec_add, toBitVec_not, toBitVec_one]
    exact Bits.lowBit_eq_twoPow ht
  -- some bit of `p0 ^^^ p1` under both masks is set, and `t` is at most it
  obtain ⟨j0, hj0⟩ := exists_set_bit hd
  simp only [bit_and, hM0, hM1, Bool.and_eq_true, decide_eq_true_eq] at hj0
  obtain ⟨⟨hxj, hj0n0⟩, hj0n1⟩ := hj0
  have htj : t ≤ j0 := by
    apply Classical.byContradiction
    intro hlt
    have := ht.below j0 (by omega)
    change bit (p0 ^^^ p1) j0 = false at this
    rw [hxj] at this
    cases this
  have hset : bit (p0 ^^^ p1) t = true := ht.set
  refine ⟨t, hlow, by omega, by omega, ?_, fun j hj => ?_⟩
  · rw [bit_xor] at hset
    intro he; rw [he] at hset; simp at hset
  · have := ht.below j hj
    change bit (p0 ^^^ p1) j = false at this
    rw [bit_xor] at this
    simpa using this

theorem bit_join_k0 {p0 p1 M0 M1 k : K} {n0 n1 : Nat}
    (hM0 : LowMask M0 n0) (hM1 : LowMask M1 n1)
    (hd : (p0 ^^^ p1) &&& M0 &&& M1 ≠ 0) (hk : k &&& M0 = p0) :
    k &&& (lowBit (p0 ^^^ p1) - 1) = p0 &&& (lowBit (p0 ^^^ p1) - 1) ∧
    (k &&& lowBit (p0 ^^^ p1) = 0 ↔ p0 &&& lowBit (p0 ^^^ p1) = 0) := by
  obtain ⟨t, hb, ht0, _, _, _⟩ := branchingBit_spec hM0 hM1 hd
  have hk' := ((and_lowMask_eq_iff hM0).mp hk).1
  refine ⟨?_, ?_⟩
  · exact and_lowMask_eq_and_of_agree hb.bit_sub_one fun j hj => hk' j (by omega)
  · rw [hb.and_eq_zero_iff, hb.and_eq_zero_iff, hk' t ht0]

theorem bit_join_k1 {p0 p1 M0 M1 k : K} {n0 n1 : Nat}
    (hM0 : LowMask M0 n0) (hM1 : LowMask M1 n1)
    (hd : (p0 ^^^ p1) &&& M0 &&& M1 ≠ 0) (hk : k &&& M1 = p1) :
    k &&& (lowBit (p0 ^^^ p1) - 1) = p0 &&& (lowBit (p0 ^^^ p1) - 1) ∧
    (k &&& lowBit (p0 ^^^ p1) = 0 ↔ ¬ p0 &&& lowBit (p0 ^^^ p1) = 0) := by
  obtain ⟨t, hb, _, ht1, hne, hbelow⟩ := branchingBit_spec hM0 hM1 hd
  have hk' := ((and_lowMask_eq_iff hM1).mp hk).1
  refine ⟨?_, ?_⟩
  · exact and_lowMask_eq_and_of_agree hb.bit_sub_one fun j hj =>
      (hk' j (by omega)).trans (hbelow j hj).symm
  · rw [hb.and_eq_zero_iff, hb.and_eq_zero_iff, hk' t ht1]
    cases h0 : bit p0 t <;> cases h1 : bit p1 t <;> simp_all

/-- The prefix of a join is masked by its own mask. -/
theorem and_and_self (p M : K) : (p &&& M) &&& M = p &&& M := by
  rw [eq_iff_bits]; intro j; simp

/-- Two branches that are neither equal nor nested have prefixes that
differ under both masks. -/
theorem bit_else {p q m n : K} (hm : IsBit m) (hn : IsBit n)
    (hp : p &&& (m - 1) = p) (hq : q &&& (n - 1) = q)
    (h1 : ¬ (m = n ∧ p = q)) (h2 : ¬ (m < n ∧ q &&& (m - 1) = p))
    (h3 : ¬ (n < m ∧ p &&& (n - 1) = q)) :
    (p ^^^ q) &&& (m - 1) &&& (n - 1) ≠ 0 := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hn
  have hp' := ((and_lowMask_eq_iff hi.bit_sub_one).mp hp).2
  have hq' := ((and_lowMask_eq_iff hj.bit_sub_one).mp hq).2
  intro hz
  -- below both bounds, `p` and `q` agree
  have agree : ∀ l, l < i → l < j → bit p l = bit q l := by
    intro l hli hlj
    have := (eq_iff_bits.mp hz) l
    simp only [bit_and, bit_xor, hi.bit_sub_one, hj.bit_sub_one, hli, hlj, decide_true,
      Bool.and_true, bit_zero] at this
    simpa using this
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · apply h2
    refine ⟨(hi.lt_iff hj).mpr hij, ?_⟩
    rw [and_lowMask_eq_iff hi.bit_sub_one]
    exact ⟨fun l hl => (agree l hl (by omega)).symm, hp'⟩
  · subst hij
    apply h1
    refine ⟨toBitVec_inj (hi.eq.trans hj.eq.symm), ?_⟩
    rw [eq_iff_bits]
    intro l
    by_cases hl : l < i
    · exact agree l hl hl
    · rw [hp' l (by omega), hq' l (by omega)]
  · apply h3
    refine ⟨(hj.lt_iff hi).mpr hij, ?_⟩
    rw [and_lowMask_eq_iff hj.bit_sub_one]
    exact ⟨fun l hl => agree l (by omega) hl, hq'⟩

/-- A key under a branch on `n` that is nested in a branch on a lower bit
`m` with prefix `p` agrees with `p` below `m`, and its bit `m` is that of
the nested prefix `q`. -/
theorem bit_sub {p q m n k : K} (hm : IsBit m) (hn : IsBit n) (hmn : m < n)
    (hpre : q &&& (m - 1) = p) (hk : k &&& (n - 1) = q) :
    k &&& (m - 1) = p ∧ (k &&& m = 0 ↔ q &&& m = 0) := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hn
  have hij : i < j := (hi.lt_iff hj).mp hmn
  have hk' := ((and_lowMask_eq_iff hj.bit_sub_one).mp hk).1
  have hpre' := (and_lowMask_eq_iff hi.bit_sub_one).mp hpre
  refine ⟨?_, ?_⟩
  · rw [and_lowMask_eq_iff hi.bit_sub_one]
    exact ⟨fun l hl => (hk' l (by omega)).trans (hpre'.1 l hl), hpre'.2⟩
  · rw [hi.and_eq_zero_iff, hi.and_eq_zero_iff, hk' i hij]

/-- Two distinct keys differ under the masks of two leaves. -/
theorem bit_leaf_ne {k k' : K} (h : k ≠ k') : (k ^^^ k') &&& allOnes &&& allOnes ≠ 0 := by
  intro hz
  apply h
  rw [eq_iff_bits]
  intro j
  have := (eq_iff_bits.mp hz) j
  simp only [bit_and, bit_xor, bit_allOnes, bit_zero] at this
  by_cases hj : j < W
  · simp only [hj, decide_true, Bool.and_true] at this
    simpa using this
  · rw [bit_ge (k := k) (Nat.not_lt.mp hj), bit_ge (k := k') (Nat.not_lt.mp hj)]

/-- A key outside a branch's prefix differs from the prefix under the
branch's mask. -/
theorem bit_key_br {k p M : K} (hp : p &&& M = p) (h : ¬ k &&& M = p) :
    (k ^^^ p) &&& allOnes &&& M ≠ 0 := by
  intro hz
  apply h
  rw [eq_iff_bits]
  intro j
  have hz' := (eq_iff_bits.mp hz) j
  have hp' := (eq_iff_bits.mp hp) j
  simp only [bit_and, bit_xor, bit_allOnes, bit_zero] at hz' hp' ⊢
  by_cases hj : j < W
  · simp only [hj, decide_true, Bool.and_true] at hz'
    cases h0 : bit k j <;> cases h1 : bit p j <;> cases h2 : bit M j <;> simp_all
  · have h1 := bit_ge (k := p) (Nat.not_lt.mp hj)
    have h2 := bit_ge (k := k) (Nat.not_lt.mp hj)
    simp [h1, h2]

/-- Two branches holding the same keys have the same header: each branch
splits two of its keys at its bit, and both trees hold those keys. -/
theorem bit_header {p m p' m' k1 k2 j1 j2 : K} (hm : IsBit m) (hm' : IsBit m')
    (a1 : k1 &&& (m' - 1) = p') (a2 : k2 &&& (m' - 1) = p')
    (b1 : k1 &&& m = 0) (b2 : k2 &&& m ≠ 0) (c1 : k1 &&& (m - 1) = p)
    (d1 : j1 &&& (m - 1) = p) (d2 : j2 &&& (m - 1) = p)
    (e1 : j1 &&& m' = 0) (e2 : j2 &&& m' ≠ 0) :
    m = m' ∧ p = p' := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨i', hi'⟩ := hm'
  rw [hi.and_eq_zero_iff] at b1
  rw [ne_eq, hi.and_eq_zero_iff] at b2
  rw [hi'.and_eq_zero_iff] at e1
  rw [ne_eq, hi'.and_eq_zero_iff] at e2
  have a1' := ((and_lowMask_eq_iff hi'.bit_sub_one).mp a1).1
  have a2' := ((and_lowMask_eq_iff hi'.bit_sub_one).mp a2).1
  have d1' := ((and_lowMask_eq_iff hi.bit_sub_one).mp d1).1
  have d2' := ((and_lowMask_eq_iff hi.bit_sub_one).mp d2).1
  have hle : i' ≤ i := by
    apply Classical.byContradiction
    intro hlt
    have := (a1' i (by omega)).trans (a2' i (by omega)).symm
    rw [b1] at this
    exact b2 this.symm
  have hge : i ≤ i' := by
    apply Classical.byContradiction
    intro hlt
    have := (d1' i' (by omega)).trans (d2' i' (by omega)).symm
    rw [e1] at this
    exact e2 this.symm
  have hii : i = i' := by omega
  subst hii
  have hmm : m = m' := toBitVec_inj (hi.eq.trans hi'.eq.symm)
  subst hmm
  exact ⟨rfl, c1.symm.trans a1⟩

end PatriciaKey

end LeanSparta
