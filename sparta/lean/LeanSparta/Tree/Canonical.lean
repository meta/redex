/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Tree.WF

/-!
# Canonical shape and `equal`

Two well-formed trees with the same contents are the same tree, so
structural equality decides equality of contents.
-/

namespace LeanSparta.Tree

open PatriciaKey

variable {K α : Type} [PatriciaKey K]

/-! ## Canonical shape and `equal` -/

theorem pre_of_find {p m k : K} {v : α} {l r : Tree K α} (w : WF (.br p m l r))
    (hf : (Tree.br p m l r).find? k = some v) : k &&& (m - 1) = p :=
  AllKeys_of_find (P := fun x => x &&& (m - 1) = p) (AllKeys_br_prefix w) hf

/-- A leaf and a well-formed branch never hold the same bindings: the
branch's children hold two different keys. -/
theorem leaf_find_ne_br {k p m : K} {v : α} {l r : Tree K α} (w : WF (.br p m l r))
    (h : ∀ x, (Tree.leaf k v).find? x = (Tree.br p m l r).find? x) : False := by
  obtain ⟨k1, v1, k2, v2, h1, h2, b1, b2⟩ := exists_find_children w
  have e1 := h k1
  have e2 := h k2
  simp only [find?, b1, b2, ite_true, ite_false, h1, h2] at e1 e2
  by_cases x1 : k1 = k
  · by_cases x2 : k2 = k
    · subst x1; subst x2; exact b2 b1
    · simp [x2] at e2
  · simp [x1] at e1

/-- **Same contents, same tree.** Patricia trees are canonical: two
well-formed trees with the same contents are the same tree. -/
theorem ext : ∀ {s t : Tree K α}, WF s → WF t → (∀ k, s.find? k = t.find? k) → s = t
  | .nil, .nil, _, _, _ => rfl
  | .nil, .leaf k v, _, _, h => by have := h k; simp [find?] at this
  | .nil, .br p m l r, _, wt, h => by
    obtain ⟨k, v, hk⟩ := exists_find wt br_ne_nil
    have := h k; rw [hk] at this; cases this
  | .leaf k v, .nil, _, _, h => by have := h k; simp [find?] at this
  | .leaf k v, .leaf k' v', _, _, h => by
    have := h k
    by_cases he : k = k'
    · subst he; simp [find?] at this; rw [this]
    · simp [find?, he] at this
  | .leaf k v, .br p m l r, _, wt, h => (leaf_find_ne_br wt h).elim
  | .br p m l r, .nil, ws, _, h => by
    obtain ⟨k, v, hk⟩ := exists_find ws br_ne_nil
    have := h k; rw [hk] at this; cases this
  | .br p m l r, .leaf k v, ws, _, h => (leaf_find_ne_br ws fun x => (h x).symm).elim
  | .br p m l r, .br p' m' l' r', ws, wt, h => by
    -- Each branch splits two of its keys at its bit, and the other tree
    -- holds those keys too, so the two headers agree.
    obtain ⟨k1, v1, k2, v2, h1, h2, b1, b2⟩ := exists_find_children ws
    obtain ⟨j1, w1, j2, w2, g1, g2, e1, e2⟩ := exists_find_children wt
    have tk1 : (Tree.br p' m' l' r').find? k1 = some v1 := by
      rw [← h k1]; simp [find?, b1, h1]
    have tk2 : (Tree.br p' m' l' r').find? k2 = some v2 := by
      rw [← h k2]; simp [find?, b2, h2]
    have sj1 : (Tree.br p m l r).find? j1 = some w1 := by
      rw [h j1]; simp [find?, e1, g1]
    have sj2 : (Tree.br p m l r).find? j2 = some w2 := by
      rw [h j2]; simp [find?, e2, g2]
    have sk1 : (Tree.br p m l r).find? k1 = some v1 := by simp [find?, b1, h1]
    obtain ⟨rfl, rfl⟩ := bit_header ws.isBit wt.isBit
      (a1 := pre_of_find wt tk1) (a2 := pre_of_find wt tk2) (b1 := b1) (b2 := b2)
      (c1 := pre_of_find ws sk1) (d1 := pre_of_find ws sj1) (d2 := pre_of_find ws sj2)
      (e1 := e1) (e2 := e2)
    have hl : ∀ k, l.find? k = l'.find? k := fun k => by
      by_cases hk : k &&& m = 0
      · have := h k; simpa [find?, hk] using this
      · rw [none_of_bit0 (ws.left_keys.imp fun _ h => h.2) hk,
          none_of_bit0 (wt.left_keys.imp fun _ h => h.2) hk]
    have hr : ∀ k, r.find? k = r'.find? k := fun k => by
      by_cases hk : k &&& m = 0
      · rw [none_of_bit1 (ws.right_keys.imp fun _ h => h.2) hk,
          none_of_bit1 (wt.right_keys.imp fun _ h => h.2) hk]
      · have := h k; simpa [find?, hk] using this
    rw [Tree.ext ws.left wt.left hl, Tree.ext ws.right wt.right hr]

/-- `equal` (Sparta's `is_tree_equal`, without its shortcuts) is structural
equality, for any trees, when `eq` is equality on values. -/
theorem equal_iff_eq (eq : α → α → Bool) (heq : ∀ a b, eq a b = true ↔ a = b) :
    ∀ {s t : Tree K α}, equal eq s t = true ↔ s = t := by
  intro s
  induction s with
  | nil => intro t; cases t <;> simp [equal]
  | leaf k a => intro t; cases t <;> simp [equal, heq]
  | br p m l r ihl ihr =>
    intro t
    cases t with
    | br p' m' l' r' =>
      simp only [equal, Bool.and_eq_true, beq_iff_eq, ihl, ihr, Tree.br.injEq]
      constructor
      · intro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨a, b, c, d⟩
      · intro ⟨a, b, c, d⟩; exact ⟨⟨⟨a, b⟩, c⟩, d⟩
    | _ => simp [equal]

/-- So on well-formed trees `equal` decides equality of contents. -/
theorem equal_spec (eq : α → α → Bool) (heq : ∀ a b, eq a b = true ↔ a = b)
    {s t : Tree K α} (ws : WF s) (wt : WF t) :
    equal eq s t = true ↔ ∀ k, s.find? k = t.find? k := by
  rw [equal_iff_eq eq heq]
  exact ⟨fun h _ => h ▸ rfl, Tree.ext ws wt⟩


end LeanSparta.Tree
