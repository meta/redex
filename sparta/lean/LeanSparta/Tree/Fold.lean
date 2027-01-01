/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Tree.WF

/-!
# Iteration, size and `any`

Iteration (`toList`, and `fold` over it) visits every binding of the tree
exactly once, so `size` counts the keys, and `any` asks whether one of
those bindings satisfies a predicate.
-/

namespace LeanSparta.Tree

open PatriciaKey

variable {K α : Type} [PatriciaKey K]

omit [PatriciaKey K] in
theorem AllKeys_of_mem_toList {P : K → Prop} :
    ∀ {t : Tree K α} {kv : K × α}, AllKeys P t → kv ∈ toList t → P kv.1
  | .nil, _, _, h => by simp [toList] at h
  | .leaf k v, kv, hP, h => by
    simp only [toList, List.mem_singleton] at h
    subst h; exact hP
  | .br _ _ l r, kv, ⟨hl, hr⟩, h => by
    simp only [toList, List.mem_append] at h
    rcases h with h | h
    · exact AllKeys_of_mem_toList hl h
    · exact AllKeys_of_mem_toList hr h

/-- Iteration lists exactly the bindings of the tree. -/
theorem mem_toList : ∀ {t : Tree K α}, WF t → ∀ k v, (k, v) ∈ toList t ↔ t.find? k = some v
  | .nil, _, k, v => by simp [toList, find?]
  | .leaf k' v', _, k, v => by
    by_cases h : k = k'
    · subst h; simp [toList, find?, eq_comm]
    · simp [toList, find?, h]
  | .br p m l r, w, k, v => by
    simp only [toList, List.mem_append, find?]
    by_cases hk : k &&& m = 0
    · simp only [hk, ite_true, ← mem_toList w.left]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd hk (AllKeys_of_mem_toList w.right_keys h).2
      · exact Or.inl
    · simp only [hk, ite_false, ← mem_toList w.right]
      constructor
      · rintro (h | h)
        · exact absurd (AllKeys_of_mem_toList w.left_keys h).2 hk
        · exact h
      · exact Or.inr

/-- Iteration visits each key once. -/
theorem toList_keys_distinct :
    ∀ {t : Tree K α}, WF t → ((toList t).map Prod.fst).Nodup
  | .nil, _ => by simp [toList]
  | .leaf _ _, _ => by simp [toList]
  | .br _ m l r, w => by
    simp only [toList, List.map_append, List.nodup_append]
    refine ⟨toList_keys_distinct w.left, toList_keys_distinct w.right, ?_⟩
    -- A key of the left child has bit `m` clear, a key of the right child has
    -- it set.
    intro a ha b hb he
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨kv', hkv', rfl⟩ := List.mem_map.mp hb
    exact (AllKeys_of_mem_toList w.right_keys hkv').2
      (he ▸ (AllKeys_of_mem_toList w.left_keys hkv).2)

omit [PatriciaKey K] in
theorem size_eq_length_toList : ∀ t : Tree K α, t.size = t.toList.length
  | .nil => rfl
  | .leaf _ _ => rfl
  | .br _ _ l r => by
    simp only [size, toList, List.length_append, size_eq_length_toList l,
      size_eq_length_toList r]

omit [PatriciaKey K] in
theorem fold_eq_foldl {β : Type} (f : β → K → α → β) :
    ∀ (init : β) (t : Tree K α),
      fold f init t = (toList t).foldl (fun acc kv => f acc kv.1 kv.2) init
  | _, .nil => rfl
  | _, .leaf _ _ => rfl
  | init, .br _ _ l r => by
    simp only [fold, toList, List.foldl_append]
    rw [fold_eq_foldl f init l, fold_eq_foldl f _ r]

omit [PatriciaKey K] in
theorem any_eq_toList_any (pred : K → α → Bool) :
    ∀ t : Tree K α, any pred t = (toList t).any fun kv => pred kv.1 kv.2
  | .nil => rfl
  | .leaf _ _ => by simp [any, toList]
  | .br _ _ l r => by
    simp only [any, toList, List.any_append, any_eq_toList_any pred l,
      any_eq_toList_any pred r]

end LeanSparta.Tree
