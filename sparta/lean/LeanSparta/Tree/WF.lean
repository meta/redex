/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Tree

/-!
# The shape invariant, and insert, remove and update

The model of a tree is the partial function `find?`. `WF` is the shape
invariant Sparta assumes: each branch bit is a single bit, every key under
a branch agrees with its prefix below the bit and sits on the side the bit
selects, and no branch has an empty child.
-/

namespace LeanSparta.Tree

open PatriciaKey

variable {K α : Type} [PatriciaKey K]

/-- Every key of the tree satisfies `P`. -/
def AllKeys (P : K → Prop) : Tree K α → Prop
  | .nil => True
  | .leaf k _ => P k
  | .br _ _ l r => AllKeys P l ∧ AllKeys P r

/-- `k` agrees with the prefix `p` on the bits below the bit `m`: it belongs
under a branch `br p m ..`. -/
abbrev MatchesPrefix (p m k : K) : Prop := k &&& (m - 1) = p

/-- `k` belongs in the left child of a branch `br p m ..`: its bit `m` is 0. -/
abbrev InLeft (p m k : K) : Prop := MatchesPrefix p m k ∧ k &&& m = 0

/-- `k` belongs in the right child of a branch `br p m ..`: its bit `m` is 1. -/
abbrev InRight (p m k : K) : Prop := MatchesPrefix p m k ∧ k &&& m ≠ 0

/-- The shape invariant Sparta assumes: each branch tests a single bit `m`,
its prefix `p` has no bits at or above `m`, neither child is empty, and
every key sits on the side of each branch that its bit `m` selects. -/
def WF : Tree K α → Prop
  | .nil => True
  | .leaf _ _ => True
  | .br p m l r =>
    IsBit m ∧ p &&& (m - 1) = p ∧ l ≠ .nil ∧ r ≠ .nil ∧ WF l ∧ WF r ∧
    AllKeys (InLeft p m) l ∧
    AllKeys (InRight p m) r

/-! ## The parts of a well-formed branch -/

section Parts

variable {p m : K} {l r : Tree K α}

theorem WF.isBit (w : WF (.br p m l r)) : IsBit m := w.1

theorem WF.prefix (w : WF (.br p m l r)) : p &&& (m - 1) = p := w.2.1

theorem WF.left (w : WF (.br p m l r)) : WF l := w.2.2.2.2.1

theorem WF.right (w : WF (.br p m l r)) : WF r := w.2.2.2.2.2.1

theorem WF.left_ne_nil (w : WF (.br p m l r)) : l ≠ .nil := w.2.2.1

theorem WF.right_ne_nil (w : WF (.br p m l r)) : r ≠ .nil := w.2.2.2.1

theorem WF.left_keys (w : WF (.br p m l r)) :
    AllKeys (InLeft p m) l := w.2.2.2.2.2.2.1

theorem WF.right_keys (w : WF (.br p m l r)) :
    AllKeys (InRight p m) r := w.2.2.2.2.2.2.2

end Parts

/-! ## Basic facts -/

theorem contains_iff {t : Tree K α} {k : K} :
    t.contains k = true ↔ ∃ v, t.find? k = some v :=
  Option.isSome_iff_exists

omit [PatriciaKey K] in
theorem AllKeys.imp {P Q : K → Prop} (h : ∀ k, P k → Q k) :
    ∀ {t : Tree K α}, AllKeys P t → AllKeys Q t
  | .nil, _ => trivial
  | .leaf _ _, hp => h _ hp
  | .br _ _ _ _, ⟨hl, hr⟩ => ⟨AllKeys.imp h hl, AllKeys.imp h hr⟩

theorem find?_eq_none_of_AllKeys {P : K → Prop} {k : K} :
    ∀ {t : Tree K α}, AllKeys P t → ¬ P k → t.find? k = none
  | .nil, _, _ => rfl
  | .leaf k' _, h, hk => by
    simp only [find?]
    split
    · next he => subst he; exact absurd h hk
    · rfl
  | .br _ m _ _, ⟨hl, hr⟩, hk => by
    simp only [find?]
    split
    · exact find?_eq_none_of_AllKeys hl hk
    · exact find?_eq_none_of_AllKeys hr hk

theorem AllKeys_of_find {P : K → Prop} {k : K} {v : α} {t : Tree K α}
    (h : AllKeys P t) (hf : t.find? k = some v) : P k := by
  by_cases hk : P k
  · exact hk
  · rw [find?_eq_none_of_AllKeys h hk] at hf; cases hf

omit [PatriciaKey K] in
theorem AllKeys_mkBr {P : K → Prop} {p m : K} {l r : Tree K α}
    (hl : AllKeys P l) (hr : AllKeys P r) : AllKeys P (mkBr p m l r) := by
  unfold mkBr
  split
  · exact hr
  · exact hl
  · exact ⟨hl, hr⟩

theorem find?_mkBr {p m : K} {l r : Tree K α}
    (hl : AllKeys (fun k => k &&& m = 0) l) (hr : AllKeys (fun k => k &&& m ≠ 0) r) (k : K) :
    (mkBr p m l r).find? k = if k &&& m = 0 then l.find? k else r.find? k := by
  unfold mkBr
  split
  · by_cases h : k &&& m = 0
    · simp only [h, ite_true, find?]
      exact find?_eq_none_of_AllKeys hr (by simp [h])
    · simp [h]
  · by_cases h : k &&& m = 0
    · simp [h]
    · simp only [h, ite_false, find?]
      exact find?_eq_none_of_AllKeys hl h
  · rfl

theorem WF_mkBr {p m : K} {l r : Tree K α} (hm : IsBit m) (hp : p &&& (m - 1) = p)
    (wl : WF l) (wr : WF r)
    (hl : AllKeys (InLeft p m) l)
    (hr : AllKeys (InRight p m) r) :
    WF (mkBr p m l r) := by
  unfold mkBr
  split
  · exact wr
  · exact wl
  · next h1 h2 => exact ⟨hm, hp, h1, h2, wl, wr, hl, hr⟩

omit [PatriciaKey K] in
/-- `mkBr` of two non-empty children is the branch itself. -/
theorem mkBr_of_ne_nil {p m : K} {l r : Tree K α} (hl : l ≠ .nil) (hr : r ≠ .nil) :
    mkBr p m l r = .br p m l r := by
  unfold mkBr
  split
  · exact absurd rfl hl
  · exact absurd rfl hr
  · rfl

theorem AllKeys_join {P : K → Prop} {p0 p1 : K} {t0 t1 : Tree K α}
    (h0 : AllKeys P t0) (h1 : AllKeys P t1) : AllKeys P (join p0 t0 p1 t1) := by
  unfold join
  dsimp only
  split
  · exact ⟨h0, h1⟩
  · exact ⟨h1, h0⟩

/-- The facts `join` needs about its two trees. -/
structure JoinOk (p0 : K) (t0 : Tree K α) (M0 p1 : K) (t1 : Tree K α) (M1 : K) :
    Prop where
  hM0 : IsLowMask M0
  hM1 : IsLowMask M1
  hd : (p0 ^^^ p1) &&& M0 &&& M1 ≠ 0
  a0 : AllKeys (fun k => k &&& M0 = p0) t0
  a1 : AllKeys (fun k => k &&& M1 = p1) t1
  w0 : WF t0
  w1 : WF t1
  n0 : t0 ≠ .nil
  n1 : t1 ≠ .nil

theorem JoinOk.wf {p0 M0 p1 M1 : K} {t0 t1 : Tree K α}
    (h : JoinOk p0 t0 M0 p1 t1 M1) : WF (join p0 t0 p1 t1) := by
  obtain ⟨⟨_, hM0⟩, ⟨_, hM1⟩, hd, a0, a1, w0, w1, ne0, ne1⟩ := h
  have hbit : IsBit (lowBit (p0 ^^^ p1)) :=
    let ⟨t, hb, _⟩ := branchingBit_spec hM0 hM1 hd
    ⟨t, hb⟩
  have hpm := and_and_self p0 (lowBit (p0 ^^^ p1) - 1)
  unfold join
  dsimp only
  split
  · next hz =>
    refine ⟨hbit, hpm, ne0, ne1, w0, w1, ?_, ?_⟩
    · exact a0.imp fun k hk =>
        let h := bit_join_k0 hM0 hM1 hd hk
        ⟨h.1, h.2.2 hz⟩
    · exact a1.imp fun k hk =>
        let h := bit_join_k1 hM0 hM1 hd hk
        ⟨h.1, fun hk0 => h.2.1 hk0 hz⟩
  · next hz =>
    refine ⟨hbit, hpm, ne1, ne0, w1, w0, ?_, ?_⟩
    · exact a1.imp fun k hk =>
        let h := bit_join_k1 hM0 hM1 hd hk
        ⟨h.1, h.2.2 hz⟩
    · exact a0.imp fun k hk =>
        let h := bit_join_k0 hM0 hM1 hd hk
        ⟨h.1, fun hk0 => hz (h.2.1 hk0)⟩

/-- The two trees of a `join` hold no common key, and the join holds both. -/
theorem JoinOk.find {p0 M0 p1 M1 : K} {t0 t1 : Tree K α}
    (h : JoinOk p0 t0 M0 p1 t1 M1) (k : K) :
    (t0.find? k = none ∨ t1.find? k = none) ∧
    (join p0 t0 p1 t1).find? k = (t0.find? k).or (t1.find? k) := by
  obtain ⟨⟨_, hM0⟩, ⟨_, hM1⟩, hd, a0, a1, _, _, _, _⟩ := h
  have e0 : ∀ v, t0.find? k = some v →
      (k &&& lowBit (p0 ^^^ p1) = 0 ↔ p0 &&& lowBit (p0 ^^^ p1) = 0) := fun v hf =>
    (bit_join_k0 hM0 hM1 hd (AllKeys_of_find (P := fun k => k &&& M0 = p0) a0 hf)).2
  have e1 : ∀ v, t1.find? k = some v →
      (k &&& lowBit (p0 ^^^ p1) = 0 ↔ ¬ p0 &&& lowBit (p0 ^^^ p1) = 0) := fun v hf =>
    (bit_join_k1 hM0 hM1 hd (AllKeys_of_find (P := fun k => k &&& M1 = p1) a1 hf)).2
  -- `e0` puts a key of `t0` on `p0`'s side of the branching bit and `e1`
  -- puts a key of `t1` on the other, so split on which side `p0` falls,
  -- which side `k` falls on, and what each tree holds at `k`: the
  -- impossible combinations contradict `e0` or `e1`, and the rest compute.
  unfold join
  dsimp only
  by_cases hz : p0 &&& lowBit (p0 ^^^ p1) = 0 <;>
    by_cases hk : k &&& lowBit (p0 ^^^ p1) = 0 <;>
    cases h0 : t0.find? k <;> cases h1 : t1.find? k <;>
    simp_all [find?]

/-- Every key of a well-formed branch agrees with its prefix. -/
theorem AllKeys_br_prefix {p m : K} {l r : Tree K α} (w : WF (.br p m l r)) :
    AllKeys (MatchesPrefix p m) (.br p m l r) :=
  ⟨w.left_keys.imp fun _ h => h.1, w.right_keys.imp fun _ h => h.1⟩

theorem lowmask_of_WF {p m : K} {l r : Tree K α} (w : WF (.br p m l r)) :
    IsLowMask (m - 1) := w.isBit.isLowMask

theorem WF_nil : WF (Tree.nil : Tree K α) := trivial

omit [PatriciaKey K] in
theorem leaf_ne_nil {k : K} {v : α} : (Tree.leaf k v) ≠ .nil := by simp

omit [PatriciaKey K] in
theorem br_ne_nil {p m : K} {l r : Tree K α} : (Tree.br p m l r) ≠ .nil := by simp

theorem exists_find : ∀ {t : Tree K α}, WF t → t ≠ .nil → ∃ k v, t.find? k = some v
  | .nil, _, h => absurd rfl h
  | .leaf k v, _, _ => ⟨k, v, by simp [find?]⟩
  | .br _ m _ _, w, _ => by
    obtain ⟨k, v, hk⟩ := exists_find w.left w.left_ne_nil
    have hz : k &&& m = 0 := (AllKeys_of_find w.left_keys hk).2
    exact ⟨k, v, by simp [find?, hz, hk]⟩

/-- A key of each child of a branch: they differ. -/
theorem exists_find_children {p m : K} {l r : Tree K α} (w : WF (.br p m l r)) :
    ∃ k1 v1 k2 v2, l.find? k1 = some v1 ∧ r.find? k2 = some v2 ∧
      k1 &&& m = 0 ∧ k2 &&& m ≠ 0 := by
  obtain ⟨k1, v1, h1⟩ := exists_find w.left w.left_ne_nil
  obtain ⟨k2, v2, h2⟩ := exists_find w.right w.right_ne_nil
  exact ⟨k1, v1, k2, v2, h1, h2, (AllKeys_of_find w.left_keys h1).2,
    (AllKeys_of_find w.right_keys h2).2⟩

theorem none_of_bit0 {m k : K} {t : Tree K α} (h : AllKeys (fun x => x &&& m = 0) t)
    (hk : ¬ k &&& m = 0) : t.find? k = none := find?_eq_none_of_AllKeys h hk

theorem none_of_bit1 {m k : K} {t : Tree K α} (h : AllKeys (fun x => x &&& m ≠ 0) t)
    (hk : k &&& m = 0) : t.find? k = none := find?_eq_none_of_AllKeys h (by simpa using hk)

/-! ## Nested and disjoint branches

The walks over two trees meet a branch nested in a child of another, or two
branches that hold no common key. -/

/-- The keys of a branch `br q n ..` nested inside a branch on a lower
bit `m` with prefix `p`: they agree with `p` below `m`, and their bit `m` is
`q`'s. -/
theorem AllKeys_sub {p q m n : K} {t0 t1 : Tree K α} (wt : WF (.br q n t0 t1))
    (hm : IsBit m) (hmn : m < n) (hpre : q &&& (m - 1) = p) :
    AllKeys (fun k => k &&& (m - 1) = p ∧ (k &&& m = 0 ↔ q &&& m = 0)) (.br q n t0 t1) :=
  (AllKeys_br_prefix wt).imp fun _ hk => bit_sub hm wt.isBit hmn hpre hk

/-- A nested branch whose prefix has bit `m` clear lies wholly in the left
child: its keys meet that child's condition. -/
theorem AllKeys_sub_left {p q m n : K} {t0 t1 : Tree K α} (wt : WF (.br q n t0 t1))
    (hm : IsBit m) (h : m < n ∧ q &&& (m - 1) = p) (hz : q &&& m = 0) :
    AllKeys (InLeft p m) (.br q n t0 t1) :=
  (AllKeys_sub wt hm h.1 h.2).imp fun _ hk => ⟨hk.1, hk.2.2 hz⟩

/-- A nested branch whose prefix has bit `m` set lies wholly in the right
child. -/
theorem AllKeys_sub_right {p q m n : K} {t0 t1 : Tree K α} (wt : WF (.br q n t0 t1))
    (hm : IsBit m) (h : m < n ∧ q &&& (m - 1) = p) (hz : ¬ q &&& m = 0) :
    AllKeys (InRight p m) (.br q n t0 t1) :=
  (AllKeys_sub wt hm h.1 h.2).imp fun _ hk => ⟨hk.1, fun h0 => hz (hk.2.1 h0)⟩

theorem joinOk_br_br {p m q n : K} {s0 s1 t0 t1 : Tree K α}
    (ws : WF (.br p m s0 s1)) (wt : WF (.br q n t0 t1))
    (h1 : ¬ (m = n ∧ p = q)) (h2 : ¬ (m < n ∧ q &&& (m - 1) = p))
    (h3 : ¬ (n < m ∧ p &&& (n - 1) = q)) :
    JoinOk p (.br p m s0 s1) (m - 1) q (.br q n t0 t1) (n - 1) :=
  ⟨lowmask_of_WF ws, lowmask_of_WF wt, bit_else ws.isBit wt.isBit ws.prefix wt.prefix h1 h2 h3,
   AllKeys_br_prefix ws, AllKeys_br_prefix wt, ws, wt, br_ne_nil, br_ne_nil⟩

/-! ## Trees of at most one key -/

theorem find?_ofOpt (k : K) (o : Option α) (k' : K) :
    (ofOpt k o).find? k' = if k' = k then o else none := by
  cases o <;> by_cases h : k' = k <;> simp [ofOpt, find?, h]

theorem WF_ofOpt (k : K) (o : Option α) : WF (ofOpt k o) := by
  cases o <;> trivial

omit [PatriciaKey K] in
theorem AllKeys_ofOpt {P : K → Prop} (k : K) (o : Option α) (h : o ≠ none → P k) :
    AllKeys P (ofOpt k o) := by
  cases o
  · trivial
  · exact h (by simp)

/-! ## `alter`: insert, remove and update -/

theorem joinOk_leaf_leaf {k k' : K} {w v : α} (hne : k ≠ k') :
    JoinOk k (.leaf k w) allOnes k' (.leaf k' v) allOnes :=
  ⟨isLowMask_allOnes, isLowMask_allOnes, bit_leaf_ne hne, and_allOnes k, and_allOnes k',
   trivial, trivial, leaf_ne_nil, leaf_ne_nil⟩

theorem joinOk_leaf_br {k p m : K} {w : α} {l r : Tree K α}
    (wt : WF (.br p m l r)) (hne : ¬ k &&& (m - 1) = p) :
    JoinOk k (.leaf k w) allOnes p (.br p m l r) (m - 1) :=
  ⟨isLowMask_allOnes, lowmask_of_WF wt, bit_key_br wt.prefix hne, and_allOnes k,
   AllKeys_br_prefix wt, trivial, wt, leaf_ne_nil, br_ne_nil⟩

theorem WF_joinNewLeaf {g : Option α → Option α} {k p M : K} {t : Tree K α} (wt : WF t)
    (hj : ∀ w, JoinOk k (.leaf k w) allOnes p t M) : WF (joinNewLeaf g k p t) := by
  unfold joinNewLeaf
  split
  · exact wt
  · exact (hj _).wf

theorem AllKeys_joinNewLeaf {P : K → Prop} {g : Option α → Option α} {k p : K}
    {t : Tree K α} (hk : P k ∨ g none = none) (ht : AllKeys P t) :
    AllKeys P (joinNewLeaf g k p t) := by
  unfold joinNewLeaf
  split
  · exact ht
  · next w hw => exact AllKeys_join (hk.resolve_right (by simp [hw])) ht

theorem find?_joinNewLeaf {g : Option α → Option α} {k p M : K} {t : Tree K α}
    (hj : ∀ w, JoinOk k (.leaf k w) allOnes p t M) (hk : t.find? k = none) (k' : K) :
    (joinNewLeaf g k p t).find? k' = if k' = k then g none else t.find? k' := by
  unfold joinNewLeaf
  split
  · next hg => by_cases h : k' = k <;> simp [h, hg, hk]
  · next w hg =>
    rw [((hj w).find k').2]
    by_cases h : k' = k
    · subst h; simp [hg, hk, find?]
    · simp [h, find?]

theorem AllKeys_alter {P : K → Prop} {g : Option α → Option α} {k : K}
    (hk : P k ∨ g none = none) : ∀ {t : Tree K α}, AllKeys P t → AllKeys P (alter g k t)
  | .nil, _ => AllKeys_ofOpt k _ fun hg => hk.resolve_right hg
  | .leaf k' v, h => by
    simp only [alter]
    split
    · next he => subst he; exact AllKeys_ofOpt _ _ fun _ => h
    · exact AllKeys_joinNewLeaf hk h
  | .br p m l r, ⟨hl, hr⟩ => by
    simp only [alter]
    split
    · split
      · exact AllKeys_mkBr (AllKeys_alter hk hl) hr
      · exact AllKeys_mkBr hl (AllKeys_alter hk hr)
    · exact AllKeys_joinNewLeaf hk ⟨hl, hr⟩

theorem WF_alter (g : Option α → Option α) (k : K) :
    ∀ {t : Tree K α}, WF t → WF (alter g k t)
  | .nil, _ => WF_ofOpt _ _
  | .leaf k' v, _ => by
    simp only [alter]
    split
    · exact WF_ofOpt _ _
    · next hne => exact WF_joinNewLeaf trivial fun _ => joinOk_leaf_leaf hne
  | .br p m l r, w => by
    simp only [alter]
    split
    · next hpre =>
      split
      · next hz =>
        exact WF_mkBr w.isBit w.prefix (WF_alter g k w.left) w.right
          (AllKeys_alter (Or.inl ⟨hpre, hz⟩) w.left_keys) w.right_keys
      · next hz =>
        exact WF_mkBr w.isBit w.prefix w.left (WF_alter g k w.right) w.left_keys
          (AllKeys_alter (Or.inl ⟨hpre, hz⟩) w.right_keys)
    · next hpre => exact WF_joinNewLeaf w fun _ => joinOk_leaf_br w hpre

theorem find?_alter (g : Option α → Option α) (k : K) :
    ∀ {t : Tree K α}, WF t → ∀ k', (alter g k t).find? k' =
      if k' = k then g (t.find? k) else t.find? k'
  | .nil, _, k' => by
    simp only [alter, find?_ofOpt]
    by_cases h : k' = k <;> simp [h, find?]
  | .leaf k' v, _, k'' => by
    simp only [alter]
    split
    · next he =>
      subst he
      rw [find?_ofOpt]
      by_cases h : k'' = k <;> simp [h, find?]
    · next hne =>
      rw [find?_joinNewLeaf (fun _ => joinOk_leaf_leaf hne) (by simp [find?, hne])]
      by_cases h : k'' = k <;> simp [h, find?, hne]
  | .br p m l r, w, k' => by
    simp only [alter]
    split
    · next hpre =>
      split
      · next hz =>
        rw [find?_mkBr (AllKeys_alter (P := fun x => x &&& m = 0) (Or.inl hz)
              (w.left_keys.imp fun _ h => h.2)) (w.right_keys.imp fun _ h => h.2),
            find?_alter g k w.left]
        by_cases h : k' = k
        · subst h; simp [hz, find?]
        · simp only [h, ite_false, find?]
      · next hz =>
        rw [find?_mkBr (w.left_keys.imp fun _ h => h.2)
              (AllKeys_alter (P := fun x => x &&& m ≠ 0) (Or.inl hz)
              (w.right_keys.imp fun _ h => h.2)),
            find?_alter g k w.right]
        by_cases h : k' = k
        · subst h; simp [hz, find?]
        · simp only [h, ite_false, find?]
    · next hpre =>
      have hnone : (Tree.br p m l r).find? k = none :=
        find?_eq_none_of_AllKeys (AllKeys_br_prefix w) hpre
      rw [find?_joinNewLeaf (fun _ => joinOk_leaf_br w hpre) hnone, hnone]

theorem find?_insert (k : K) (v : α) {t : Tree K α} (w : WF t) (k' : K) :
    (t.insert k v).find? k' = if k' = k then some v else t.find? k' := by
  simp [insert, find?_alter _ _ w]

theorem find?_erase (k : K) {t : Tree K α} (w : WF t) (k' : K) :
    (t.erase k).find? k' = if k' = k then none else t.find? k' := by
  simp [erase, find?_alter _ _ w]

theorem WF_insert (k : K) (v : α) {t : Tree K α} (w : WF t) : WF (t.insert k v) :=
  WF_alter _ _ w

theorem WF_erase (k : K) {t : Tree K α} (w : WF t) : WF (t.erase k) :=
  WF_alter _ _ w

end LeanSparta.Tree
