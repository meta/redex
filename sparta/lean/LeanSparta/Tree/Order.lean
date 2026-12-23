/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Tree.WF

/-!
# Order: `leq` and `subset`

`leq` holds exactly when every key's values are ordered, with a key that a
tree does not hold standing for the bottom or the top of the value order.
`subset` is `leq` with every value below every other.

Each case of `leq` with the leaf, or the nested branch, on the right mirrors
a case with it on the left: swapping the two trees, reversing the order and
swapping bottom with top gives the same answer (`forall_leqOpt_swap`). So
each pair of cases shares one lemma below, stated for the left side.
-/

namespace LeanSparta.Tree

open PatriciaKey

variable {K α : Type} [PatriciaKey K]

/-! ## One key -/

/-- The kind of the default in the reversed order: bottom for top and top
for bottom. -/
def DefaultKind.flip : DefaultKind → DefaultKind
  | .bottom => .top
  | .top => .bottom

@[simp] theorem DefaultKind.flip_eq_top {kind : DefaultKind} :
    kind.flip = .top ↔ kind = .bottom := by
  cases kind <;> simp [flip]

@[simp] theorem DefaultKind.flip_eq_bottom {kind : DefaultKind} :
    kind.flip = .bottom ↔ kind = .top := by
  cases kind <;> simp [flip]

/-- The order on one key's values, with `none` for a key that a tree does
not hold: a stored value is never the default, so it is below a missing top
and above a missing bottom, and never the other way. -/
def leqOpt (le : α → α → Bool) (kind : DefaultKind) : Option α → Option α → Bool
  | none, none => true
  | some _, none => kind == .top
  | none, some _ => kind == .bottom
  | some a, some b => le a b

/-- Swapping the two values, reversing the order and flipping the kind of
the default gives the same answer. -/
theorem leqOpt_swap (le : α → α → Bool) (kind : DefaultKind) (x y : Option α) :
    leqOpt le kind x y = leqOpt (fun a b => le b a) kind.flip y x := by
  cases x <;> cases y <;> cases kind <;> rfl

theorem forall_leqOpt_swap {le : α → α → Bool} {kind : DefaultKind} {s t : Tree K α} :
    (∀ k, leqOpt le kind (s.find? k) (t.find? k) = true) ↔
      ∀ k, leqOpt (fun a b => le b a) kind.flip (t.find? k) (s.find? k) = true :=
  forall_congr' fun k => by rw [leqOpt_swap]

/-! ## The shared steps of `leq_spec` -/

section Steps

variable {le : α → α → Bool} {kind : DefaultKind}

/-- Against a leaf for `k`, every key is ordered when `k` is, and every
other key the other tree holds is above a missing key. -/
theorem forall_leqOpt_leaf {k : K} {a : α} {t : Tree K α} :
    (∀ x, leqOpt le kind ((Tree.leaf k a).find? x) (t.find? x) = true) ↔
      leqOpt le kind (some a) (t.find? k) = true ∧
        ∀ x, x ≠ k → leqOpt le kind none (t.find? x) = true := by
  constructor
  · intro h
    exact ⟨by simpa [find?] using h k, fun x hx => by simpa [find?, hx] using h x⟩
  · intro ⟨hk, hx⟩ x
    by_cases h : x = k
    · subst h; simpa [find?] using hk
    · simpa [find?, h] using hx x h

/-- A leaf is below a branch only if a missing key is the bottom: the branch
holds a key other than the leaf's. -/
theorem kind_of_leaf_br {k : K} {a : α} {p m : K} {l r : Tree K α}
    (w : WF (.br p m l r))
    (h : ∀ x, leqOpt le kind ((Tree.leaf k a).find? x) ((Tree.br p m l r).find? x) = true) :
    kind = .bottom := by
  obtain ⟨k1, v1, k2, v2, h1, h2, b1, b2⟩ := exists_find_children w
  have hne : k1 ≠ k ∨ k2 ≠ k := by
    by_cases he : k1 = k
    · exact Or.inr fun h2k => b2 (h2k ▸ he ▸ b1)
    · exact Or.inl he
  rcases hne with hne | hne
  · have := (forall_leqOpt_leaf.mp h).2 k1 hne
    simpa [find?, b1, h1, leqOpt] using this
  · have := (forall_leqOpt_leaf.mp h).2 k2 hne
    simpa [find?, b2, h2, leqOpt] using this

/-- A leaf for a key that the other tree lacks is below it only if a missing
key is the top. -/
theorem kind_of_leaf_none {k : K} {a : α} {t : Tree K α} (hf : t.find? k = none)
    (h : ∀ x, leqOpt le kind ((Tree.leaf k a).find? x) (t.find? x) = true) :
    kind = .top := by
  simpa [hf, leqOpt] using (forall_leqOpt_leaf.mp h).1

/-- With a missing key as the bottom, a leaf is below a tree holding `b` at
its key exactly when its value is below `b`. -/
theorem forall_leqOpt_leaf_some {k : K} {a b : α} {t : Tree K α} (hf : t.find? k = some b)
    (hkind : kind = .bottom) :
    (∀ x, leqOpt le kind ((Tree.leaf k a).find? x) (t.find? x) = true) ↔ le a b = true := by
  subst hkind
  rw [forall_leqOpt_leaf]
  constructor
  · intro ⟨h, _⟩; simpa [hf, leqOpt] using h
  · intro h
    refine ⟨by simpa [hf, leqOpt] using h, fun x _ => ?_⟩
    cases t.find? x <;> rfl

/-- A tree whose keys all lie in the left child of a branch: the keys of the
right child are ordered exactly when a missing key is the top, and the rest
compares with the left child. -/
theorem forall_leqOpt_br_left {p m : K} {s0 s1 t : Tree K α} (ws : WF (.br p m s0 s1))
    (ht : AllKeys (InLeft p m) t) :
    (∀ k, leqOpt le kind ((Tree.br p m s0 s1).find? k) (t.find? k) = true) ↔
      kind = .top ∧ ∀ k, leqOpt le kind (s0.find? k) (t.find? k) = true := by
  have tnone : ∀ k, ¬ k &&& m = 0 → t.find? k = none := fun k hk =>
    none_of_bit0 (ht.imp fun _ h => h.2) hk
  have s0none : ∀ k, ¬ k &&& m = 0 → s0.find? k = none := fun k hk =>
    none_of_bit0 (ws.left_keys.imp fun _ h => h.2) hk
  constructor
  · intro h
    obtain ⟨_, _, k2, v2, _, h2, _, b2⟩ := exists_find_children ws
    have hkind : kind = .top := by
      simpa [find?, b2, h2, tnone k2 b2, leqOpt] using h k2
    refine ⟨hkind, fun k => ?_⟩
    by_cases hk : k &&& m = 0
    · simpa [find?, hk] using h k
    · rw [s0none k hk, tnone k hk]; rfl
  · intro ⟨hkind, h⟩ k
    by_cases hk : k &&& m = 0
    · simpa [find?, hk] using h k
    · subst hkind
      rw [tnone k hk]
      cases (Tree.br p m s0 s1).find? k <;> rfl

/-- A tree whose keys all lie in the right child of a branch. -/
theorem forall_leqOpt_br_right {p m : K} {s0 s1 t : Tree K α} (ws : WF (.br p m s0 s1))
    (ht : AllKeys (InRight p m) t) :
    (∀ k, leqOpt le kind ((Tree.br p m s0 s1).find? k) (t.find? k) = true) ↔
      kind = .top ∧ ∀ k, leqOpt le kind (s1.find? k) (t.find? k) = true := by
  have tnone : ∀ k, k &&& m = 0 → t.find? k = none := fun k hk =>
    none_of_bit1 (ht.imp fun _ h => h.2) hk
  have s1none : ∀ k, k &&& m = 0 → s1.find? k = none := fun k hk =>
    none_of_bit1 (ws.right_keys.imp fun _ h => h.2) hk
  constructor
  · intro h
    obtain ⟨k1, v1, _, _, h1, _, b1, _⟩ := exists_find_children ws
    have hkind : kind = .top := by
      simpa [find?, b1, h1, tnone k1 b1, leqOpt] using h k1
    refine ⟨hkind, fun k => ?_⟩
    by_cases hk : k &&& m = 0
    · rw [s1none k hk, tnone k hk]; rfl
    · simpa [find?, hk] using h k
  · intro ⟨hkind, h⟩ k
    by_cases hk : k &&& m = 0
    · subst hkind
      rw [tnone k hk]
      cases (Tree.br p m s0 s1).find? k <;> rfl
    · simpa [find?, hk] using h k

end Steps

/-! ## leq -/

/-- **`leq` by keys.** `leq` holds exactly when every key's values are
ordered. -/
theorem leq_spec (le : α → α → Bool) (kind : DefaultKind) {s t : Tree K α}
    (ws : WF s) (wt : WF t) :
    leq le kind s t = true ↔ ∀ k, leqOpt le kind (s.find? k) (t.find? k) = true := by
  revert ws wt
  fun_induction leq le kind s t with
  | case1 =>
    intro _ _
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | case2 t hne =>
    -- the empty tree against a non-empty one
    intro _ wt
    obtain ⟨k, v, hk⟩ := exists_find wt hne
    constructor
    · intro h x
      cases hx : t.find? x <;> simp_all [find?, leqOpt]
    · intro h
      simpa [find?, hk, leqOpt] using h k
  | case3 s hne =>
    intro ws _
    obtain ⟨k, v, hk⟩ := exists_find ws hne
    constructor
    · intro h x
      cases hx : s.find? x <;> simp_all [find?, leqOpt]
    · intro h
      simpa [find?, hk, leqOpt] using h k
  | case4 k a k' b =>
    intro _ _
    constructor
    · intro h x
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hle⟩ := h
      by_cases hx : x = k <;> simp [find?, hx, leqOpt, hle]
    · intro h
      by_cases he : k = k'
      · subst he
        simpa [find?, leqOpt] using h k
      · have hk := h k
        simp [find?, leqOpt, he] at hk
        have hk' := h k'
        simp [find?, leqOpt, Ne.symm he] at hk'
        simp_all
  -- A leaf on the left and a branch on the right.
  | case5 k a t hn hl htop =>
    intro _ wt
    cases t with
    | nil => exact absurd rfl hn
    | leaf k' b => exact absurd rfl (hl k' b)
    | br q n t0 t1 =>
      simp only [Bool.false_eq_true, false_iff]
      intro h
      simp [kind_of_leaf_br wt h] at htop
  | case6 k a t _ _ htop hf =>
    intro _ _
    simp only [Bool.false_eq_true, false_iff]
    intro h
    simp [kind_of_leaf_none hf h] at htop
  | case7 k a t _ _ htop v hf =>
    intro _ _
    exact (forall_leqOpt_leaf_some hf htop).symm
  -- The mirror cases: a branch on the left and a leaf on the right.
  | case8 s k b hn hl htop =>
    intro ws _
    cases s with
    | nil => exact absurd rfl hn
    | leaf k' a => exact absurd rfl (hl k' a)
    | br p m s0 s1 =>
      simp only [Bool.false_eq_true, false_iff]
      intro h
      have := DefaultKind.flip_eq_bottom.mp (kind_of_leaf_br ws (forall_leqOpt_swap.mp h))
      simp [this] at htop
  | case9 s k b _ _ htop hf =>
    intro _ _
    simp only [Bool.false_eq_true, false_iff]
    intro h
    have := DefaultKind.flip_eq_top.mp (kind_of_leaf_none hf (forall_leqOpt_swap.mp h))
    simp [this] at htop
  | case10 s k b _ _ htop v hf =>
    intro _ _
    rw [forall_leqOpt_swap]
    exact (forall_leqOpt_leaf_some (le := fun a b => le b a) hf
      (DefaultKind.flip_eq_bottom.mpr htop)).symm
  -- Two branches with the same header.
  | case11 p m s0 s1 q n t0 t1 h ih0 ih1 =>
    intro ws wt
    obtain ⟨rfl, rfl⟩ := h
    rw [Bool.and_eq_true, ih0 ws.left wt.left, ih1 ws.right wt.right]
    have s0none : ∀ {k}, ¬ k &&& m = 0 → s0.find? k = none :=
      none_of_bit0 (ws.left_keys.imp fun _ h => h.2)
    have t0none : ∀ {k}, ¬ k &&& m = 0 → t0.find? k = none :=
      none_of_bit0 (wt.left_keys.imp fun _ h => h.2)
    have s1none : ∀ {k}, k &&& m = 0 → s1.find? k = none :=
      none_of_bit1 (ws.right_keys.imp fun _ h => h.2)
    have t1none : ∀ {k}, k &&& m = 0 → t1.find? k = none :=
      none_of_bit1 (wt.right_keys.imp fun _ h => h.2)
    constructor
    · intro ⟨h0, h1⟩ k
      by_cases hk : k &&& m = 0
      · simpa [find?, hk] using h0 k
      · simpa [find?, hk] using h1 k
    · intro h
      refine ⟨fun k => ?_, fun k => ?_⟩
      · by_cases hk : k &&& m = 0
        · simpa [find?, hk] using h k
        · rw [s0none hk, t0none hk]; rfl
      · by_cases hk : k &&& m = 0
        · rw [s1none hk, t1none hk]; rfl
        · simpa [find?, hk] using h k
  -- The right branch nests in a child of the left one.
  | case12 p m s0 s1 q n t0 t1 hne h ih0 ih1 =>
    intro ws wt
    rw [Bool.and_eq_true, beq_iff_eq]
    by_cases hz : q &&& m = 0
    · simp only [hz, ↓reduceIte]
      rw [ih0 ws.left wt,
        forall_leqOpt_br_left ws (AllKeys_sub_left wt ws.isBit h hz)]
    · simp only [hz, ↓reduceIte]
      rw [ih1 ws.right wt,
        forall_leqOpt_br_right ws (AllKeys_sub_right wt ws.isBit h hz)]
  -- The mirror case: the left branch nests in a child of the right one.
  | case13 p m s0 s1 q n t0 t1 hne hlt h ih0 ih1 =>
    intro ws wt
    rw [Bool.and_eq_true, beq_iff_eq, forall_leqOpt_swap]
    by_cases hz : p &&& n = 0
    · simp only [hz, ↓reduceIte]
      rw [ih0 ws wt.left,
        forall_leqOpt_br_left wt (AllKeys_sub_left ws wt.isBit h hz),
        DefaultKind.flip_eq_top, ← forall_leqOpt_swap]
    · simp only [hz, ↓reduceIte]
      rw [ih1 ws wt.right,
        forall_leqOpt_br_right wt (AllKeys_sub_right ws wt.isBit h hz),
        DefaultKind.flip_eq_top, ← forall_leqOpt_swap]
  -- Two branches that hold no common key.
  | case14 p m s0 s1 q n t0 t1 h1 h2 h3 =>
    intro ws wt
    have jo := joinOk_br_br ws wt h1 h2 h3
    simp only [Bool.false_eq_true, false_iff]
    intro hh
    obtain ⟨ks, vs, hks⟩ := exists_find ws br_ne_nil
    obtain ⟨kt, vt, hkt⟩ := exists_find wt br_ne_nil
    have nt : (Tree.br q n t0 t1).find? ks = none := by
      rcases (jo.find ks).1 with h | h
      · rw [hks] at h; cases h
      · exact h
    have ns : (Tree.br p m s0 s1).find? kt = none := by
      rcases (jo.find kt).1 with h | h
      · exact h
      · rw [hkt] at h; cases h
    have at_ks := hh ks
    have at_kt := hh kt
    rw [hks, nt] at at_ks
    rw [ns, hkt] at at_kt
    cases kind <;> simp [leqOpt] at at_ks at_kt

/-- **`subset` by keys** (Sparta's `is_subset_of`): every key of `s` is a
key of `t`. -/
theorem subset_spec {s t : Tree K α} (ws : WF s) (wt : WF t) :
    subset s t = true ↔ ∀ k, s.contains k = true → t.contains k = true := by
  unfold subset
  rw [leq_spec _ _ ws wt]
  refine forall_congr' fun k => ?_
  simp only [contains]
  cases s.find? k <;> cases t.find? k <;> simp [leqOpt]

end LeanSparta.Tree
