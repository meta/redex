/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Tree.WF

/-!
# `filter`, `transform` and `eraseMatching`

Each operation is specified by the value of every key in its result and
keeps the shape invariant. They never add a key, so every key property of
the input holds for the output.
-/

namespace LeanSparta.Tree

open PatriciaKey

variable {K α : Type} [PatriciaKey K]

/-- What an operation that keeps or drops each binding of `t` guarantees,
given the value `spec k` of each key of the result. -/
structure KeepsOk (t r : Tree K α) (spec : K → Option α) : Prop where
  wf : WF r
  find : ∀ k, r.find? k = spec k
  all : ∀ P : K → Prop, AllKeys P t → AllKeys P r

theorem KeepsOk.congr {t r : Tree K α} {spec spec' : K → Option α} (h : KeepsOk t r spec)
    (e : ∀ k, spec k = spec' k) : KeepsOk t r spec' :=
  ⟨h.wf, fun k => (h.find k).trans (e k), h.all⟩

/-- The step every such operation shares: a branch whose two children were
mapped by the operation. -/
theorem keepsOk_mkBr {p m : K} {l r l' r' : Tree K α} {specL specR : K → Option α}
    (w : WF (.br p m l r)) (hl : KeepsOk l l' specL) (hr : KeepsOk r r' specR) :
    KeepsOk (.br p m l r) (mkBr p m l' r')
      (fun k => if k &&& m = 0 then specL k else specR k) := by
  have al' := hl.all _ w.left_keys
  have ar' := hr.all _ w.right_keys
  refine ⟨WF_mkBr w.isBit w.prefix hl.wf hr.wf al' ar', fun k => ?_,
    fun P hP => AllKeys_mkBr (hl.all P hP.1) (hr.all P hP.2)⟩
  rw [find?_mkBr (al'.imp fun _ h => h.2) (ar'.imp fun _ h => h.2), hl.find, hr.find]

theorem filter_ok (pred : K → α → Bool) :
    ∀ t : Tree K α, WF t →
      KeepsOk t (filter pred t) (fun k => (t.find? k).filter (pred k))
  | .nil, _ => ⟨trivial, fun k => by simp [filter, find?], fun _ _ => trivial⟩
  | .leaf k v, _ => by
    refine ⟨?_, fun k' => ?_, fun P hP => ?_⟩
    · simp only [filter]; split <;> trivial
    · simp only [filter]
      by_cases h : k' = k
      · subst h; split <;> simp_all [find?, Option.filter]
      · split <;> simp [find?, h]
    · simp only [filter]; split
      · exact hP
      · trivial
  | .br p m l r, w =>
    (keepsOk_mkBr w (filter_ok pred l w.left) (filter_ok pred r w.right)).congr
      fun k => by by_cases hk : k &&& m = 0 <;> simp [find?, hk]

theorem transform_ok (g : α → Option α) :
    ∀ t : Tree K α, WF t → KeepsOk t (transform g t) (fun k => (t.find? k).bind g)
  | .nil, _ => ⟨trivial, fun k => by simp [transform, find?], fun _ _ => trivial⟩
  | .leaf k v, _ => by
    refine ⟨WF_ofOpt _ _, fun k' => ?_, fun P hP => AllKeys_ofOpt _ _ fun _ => hP⟩
    simp only [transform, find?_ofOpt]
    by_cases h : k' = k
    · subst h; simp [find?]
    · simp [h, find?]
  | .br p m l r, w =>
    (keepsOk_mkBr w (transform_ok g l w.left) (transform_ok g r w.right)).congr
      fun k => by by_cases hk : k &&& m = 0 <;> simp [find?, hk]

/-- A mask that shares a bit with a branch's prefix shares it with every key
of the branch. -/
theorem and_ne_zero_of_prefix {keyMask k M : K} (h : keyMask &&& (k &&& M) ≠ 0) :
    keyMask &&& k ≠ 0 := by
  intro hz
  apply h
  rw [eq_iff_bits] at hz ⊢
  intro j
  have := hz j
  simp only [bit_and, bit_zero] at this ⊢
  cases hm : bit keyMask j <;> cases hk : bit k j <;> simp_all

/-- A mask below a branch's bit that misses the branch's prefix misses every
key of the branch. -/
theorem and_eq_zero_of_lt {keyMask k p m : K} (hm : IsBit m) (hlt : keyMask < m)
    (hk : k &&& (m - 1) = p) (hp : keyMask &&& p = 0) : keyMask &&& k = 0 := by
  obtain ⟨i, hi⟩ := hm
  have hk' := ((and_lowMask_eq_iff hi.bit_sub_one).mp hk).1
  have hhigh : ∀ j, i ≤ j → bit keyMask j = false := by
    intro j hj
    have hlt' : (toBitVec keyMask).toNat < 2 ^ j := by
      have := (lt_iff keyMask m).mp hlt
      rw [hi.eq, BitVec.lt_def, BitVec.toNat_twoPow_of_lt hi.lt] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hj)
    show (toBitVec keyMask).getLsbD j = false
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow hlt'
  rw [eq_iff_bits] at hp ⊢
  intro j
  have := hp j
  simp only [bit_and, bit_zero] at this ⊢
  by_cases hj : j < i
  · rw [hk' j hj]; exact this
  · rw [hhigh j (by omega)]; simp

theorem eraseMatching_ok (keyMask : K) :
    ∀ t : Tree K α, WF t →
      KeepsOk t (eraseMatching keyMask t)
        (fun k => if keyMask &&& k = 0 then t.find? k else none)
  | .nil, _ => ⟨trivial, fun k => by simp [eraseMatching, find?], fun _ _ => trivial⟩
  | .leaf k v, _ => by
    refine ⟨?_, fun k' => ?_, fun P hP => ?_⟩
    · simp only [eraseMatching]; split <;> trivial
    · simp only [eraseMatching]
      by_cases h : k' = k
      · subst h; split <;> simp_all [find?]
      · split <;> simp [find?, h]
    · simp only [eraseMatching]; split
      · exact hP
      · trivial
  | .br p m l r, w => by
    have hpre := AllKeys_br_prefix w
    simp only [eraseMatching]
    split
    · next hhit =>
      refine ⟨trivial, fun k => ?_, fun _ _ => trivial⟩
      by_cases hk : keyMask &&& k = 0
      · have : (Tree.br p m l r).find? k = none := by
          apply find?_eq_none_of_AllKeys hpre
          intro hkp
          exact and_ne_zero_of_prefix (hkp ▸ hhit) hk
        show none = (if keyMask &&& k = 0 then _ else none)
        rw [this]; simp
      · simp [find?, hk]
    · next hmiss =>
      have hmiss' : keyMask &&& p = 0 := by simpa using hmiss
      split
      · next hlt =>
        refine ⟨w, fun k => ?_, fun _ hP => hP⟩
        by_cases hk : keyMask &&& k = 0
        · simp [hk]
        · have : (Tree.br p m l r).find? k = none := by
            apply find?_eq_none_of_AllKeys hpre
            intro hkp
            exact hk (and_eq_zero_of_lt w.isBit hlt hkp hmiss')
          show _ = (if keyMask &&& k = 0 then _ else none)
          simp [hk, this]
      · exact (keepsOk_mkBr w (eraseMatching_ok keyMask l w.left)
          (eraseMatching_ok keyMask r w.right)).congr
          fun k => by by_cases hk : k &&& m = 0 <;> simp [find?, hk]

theorem find?_filter (pred : K → α → Bool) {t : Tree K α} (w : WF t) (k : K) :
    (filter pred t).find? k = (t.find? k).filter (pred k) :=
  (filter_ok pred t w).find k

theorem find?_transform (g : α → Option α) {t : Tree K α} (w : WF t) (k : K) :
    (transform g t).find? k = (t.find? k).bind g :=
  (transform_ok g t w).find k

theorem find?_eraseMatching (keyMask : K) {t : Tree K α} (w : WF t) (k : K) :
    (eraseMatching keyMask t).find? k =
      if keyMask &&& k = 0 then t.find? k else none :=
  (eraseMatching_ok keyMask t w).find k

theorem WF_filter (pred : K → α → Bool) {t : Tree K α} (w : WF t) : WF (filter pred t) :=
  (filter_ok pred t w).wf

theorem WF_transform (g : α → Option α) {t : Tree K α} (w : WF t) : WF (transform g t) :=
  (transform_ok g t w).wf

theorem WF_eraseMatching (keyMask : K) {t : Tree K α} (w : WF t) :
    WF (eraseMatching keyMask t) :=
  (eraseMatching_ok keyMask t w).wf

end LeanSparta.Tree
