/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Tree.Filter
import LeanSparta.Tree.Fold
import LeanSparta.Tree.Shared

/-!
# Patricia-tree sets

`Set K` is Sparta's `PatriciaTreeSet`: a tree whose values carry nothing.
Sparta's sets combine with fixed functions: keep the element for union and
intersection, drop it for difference. These satisfy the laws that Sparta's
shortcuts need of a combining function (`f x x = x`, and `f x x` dropped
for difference), so sets take no conditions.
-/

namespace LeanSparta

open Tree

structure Set (K : Type) [PatriciaKey K] where
  tree : Tree K Unit
  wf : tree.WF

namespace Set

variable {K : Type} [PatriciaKey K] [RuntimeFaithful K]

private theorem lawful_unit : EqTestSound (fun _ _ : Unit => true) := fun _ _ _ => rfl

/-- The set with no element. -/
def empty : Set K := ⟨.nil, trivial⟩

/-- Whether the set has no element; Sparta's `empty()`. -/
def isEmpty (s : Set K) : Bool :=
  match s.tree with
  | .nil => true
  | _ => false

def contains (s : Set K) (k : K) : Bool := s.tree.contains k

omit [RuntimeFaithful K] in
@[simp] theorem contains_empty (k : K) : (empty : Set K).contains k = false := rfl

omit [RuntimeFaithful K] in
theorem isEmpty_iff {s : Set K} : s.isEmpty = true ↔ ∀ k, s.contains k = false := by
  obtain ⟨t, w⟩ := s
  cases t with
  | nil => simp [isEmpty, contains, Tree.contains, Tree.find?]
  | leaf k v =>
    simp only [isEmpty, Bool.false_eq_true, false_iff]
    intro h
    simpa [contains, Tree.contains, Tree.find?] using h k
  | br p m l r =>
    simp only [isEmpty, Bool.false_eq_true, false_iff]
    intro h
    obtain ⟨k, v, hk⟩ := exists_find w br_ne_nil
    simpa [contains, Tree.contains, hk] using h k

def insert (k : K) (s : Set K) : Set K :=
  ⟨alterP (fun _ _ => true) (fun _ => some ()) k s.tree s.wf lawful_unit,
   by rw [alterP_eq]; exact WF_alter _ _ s.wf⟩

def remove (k : K) (s : Set K) : Set K :=
  ⟨alterP (fun _ _ => true) (fun _ => none) k s.tree s.wf lawful_unit,
   by rw [alterP_eq]; exact WF_alter _ _ s.wf⟩

theorem contains_insert (k : K) (s : Set K) (k' : K) :
    (s.insert k).contains k' = (k' == k || s.contains k') := by
  simp only [insert, contains, Tree.contains]
  rw [alterP_eq, find?_alter _ _ s.wf]
  by_cases h : k' = k <;> simp [h]

theorem contains_remove (k : K) (s : Set K) (k' : K) :
    (s.remove k).contains k' = (k' != k && s.contains k') := by
  simp only [remove, contains, Tree.contains]
  rw [alterP_eq, find?_alter _ _ s.wf]
  by_cases h : k' = k <;> simp [h]

/-- Sparta's `union_with`. -/
def union (s t : Set K) : Set K :=
  ⟨unionP (fun _ _ => true) (fun _ _ => some ()) s.tree t.tree s.wf t.wf
    (AllV_true _) (fun _ _ => rfl) lawful_unit,
   by
    rw [unionP_eq]
    exact WF_union _ s.wf t.wf⟩

/-- Sparta's `intersection_with`. -/
def inter (s t : Set K) : Set K :=
  ⟨interP (fun _ _ => true) (fun _ _ => some ()) s.tree t.tree s.wf t.wf
    (AllV_true _) (fun _ _ => rfl) lawful_unit,
   by
    rw [interP_eq]
    exact WF_inter _ s.wf t.wf⟩

/-- Sparta's `difference_with`. -/
def diff (s t : Set K) : Set K :=
  ⟨diffP (fun _ _ => true) (fun _ _ => none) s.tree t.tree s.wf t.wf
    (AllV_true _) (fun _ _ => rfl) lawful_unit,
   by
    rw [diffP_eq]
    exact WF_diff _ s.wf t.wf⟩

theorem contains_union (s t : Set K) (k : K) :
    (s.union t).contains k = (s.contains k || t.contains k) := by
  simp only [union, contains, Tree.contains]
  rw [unionP_eq, find?_union _ s.wf t.wf]
  cases s.tree.find? k <;> cases t.tree.find? k <;> rfl

theorem contains_inter (s t : Set K) (k : K) :
    (s.inter t).contains k = (s.contains k && t.contains k) := by
  simp only [inter, contains, Tree.contains]
  rw [interP_eq, find?_inter _ s.wf t.wf]
  cases s.tree.find? k <;> cases t.tree.find? k <;> rfl

theorem contains_diff (s t : Set K) (k : K) :
    (s.diff t).contains k = (s.contains k && !t.contains k) := by
  simp only [diff, contains, Tree.contains]
  rw [diffP_eq, find?_diff _ s.wf t.wf]
  cases s.tree.find? k <;> cases t.tree.find? k <;> rfl

/-- Sparta's `is_subset_of`, computed as a `leq` with a missing element as
the bottom. -/
def isSubsetOf (s t : Set K) : Bool :=
  leqP (fun _ _ => true) .bottom s.tree t.tree s.wf t.wf (AllV_true _) (fun _ _ => rfl)

theorem isSubsetOf_iff (s t : Set K) :
    s.isSubsetOf t = true ↔ ∀ k, s.contains k = true → t.contains k = true := by
  unfold isSubsetOf
  rw [leqP_eq]
  exact subset_spec s.wf t.wf

/-- Sparta's `equals`. -/
def equals (s t : Set K) : Bool :=
  equalP (fun _ _ => true) s.tree t.tree (AllV_true _) (fun _ _ => rfl)

theorem equals_iff (s t : Set K) : s.equals t = true ↔ ∀ k, s.contains k = t.contains k := by
  unfold equals
  rw [equalP_eq,
    equal_spec _ (fun _ _ => by simp) s.wf t.wf]
  refine forall_congr' fun k => ?_
  simp only [contains, Tree.contains]
  cases s.tree.find? k <;> cases t.tree.find? k <;> simp

omit [RuntimeFaithful K] in
/-- **Same elements, same set.** Two sets with the same elements are the
same set: the same tree. -/
theorem ext {s t : Set K} (h : ∀ k, s.contains k = t.contains k) : s = t := by
  obtain ⟨u, wu⟩ := s
  obtain ⟨v, wv⟩ := t
  have : u = v := Tree.ext wu wv fun k => by
    have hk := h k
    simp only [contains, Tree.contains] at hk
    cases hu : u.find? k <;> cases hv : v.find? k <;> simp only [hu, hv, Option.isSome] at hk
    · rfl
    · cases hk
    · cases hk
    · rfl
  subst this
  rfl

/-- Sparta's `filter`. -/
def filter (pred : K → Bool) (s : Set K) : Set K :=
  ⟨Tree.filter (fun k _ => pred k) s.tree, WF_filter _ s.wf⟩

omit [RuntimeFaithful K] in
theorem contains_filter (pred : K → Bool) (s : Set K) (k : K) :
    (s.filter pred).contains k = (s.contains k && pred k) := by
  simp only [filter, contains, Tree.contains, find?_filter _ s.wf]
  cases s.tree.find? k <;> simp [Option.filter]
  split <;> simp_all

/-- Sparta's `erase_all_matching`. -/
def eraseAllMatching (keyMask : K) (s : Set K) : Set K :=
  ⟨eraseMatching keyMask s.tree, WF_eraseMatching _ s.wf⟩

omit [RuntimeFaithful K] in
theorem contains_eraseAllMatching (keyMask : K) (s : Set K) (k : K) :
    (s.eraseAllMatching keyMask).contains k = (decide (keyMask &&& k = 0) && s.contains k) := by
  simp only [eraseAllMatching, contains, Tree.contains, find?_eraseMatching _ s.wf]
  split <;> simp_all

/-- The elements in Sparta's iteration order. -/
def toList (s : Set K) : List K := s.tree.toList.map Prod.fst

/-- The number of elements. -/
def size (s : Set K) : Nat := s.tree.size

/-- Sparta's `visit`, as a fold in iteration order. -/
def fold {β : Type} (f : β → K → β) (init : β) (s : Set K) : β :=
  s.tree.fold (fun acc k _ => f acc k) init

/-- If the set has one element, that element; Sparta's `singleton`. -/
def singleton? (s : Set K) : Option K := s.tree.leafKey?

/-- A hash built like Sparta's node hashes (`PatriciaTreeBranchBase`): a leaf
hashes its key with `keyHash`, and a branch combines 0, its prefix, its bit,
its left hash and its right hash with `combine`, in that order. Sparta uses
`boost::hash` and `boost::hash_combine`, which this does not model. -/
def hash (keyHash : K → UInt64) (combine : UInt64 → UInt64 → UInt64) (s : Set K) : UInt64 :=
  go s.tree
where
  /-- The hash of a subtree. -/
  go : Tree K Unit → UInt64
    | .nil => 0
    | .leaf k _ => keyHash k
    | .br p m l r =>
      combine (combine (combine (combine 0 (keyHash p)) (keyHash m)) (go l)) (go r)

omit [RuntimeFaithful K] in
theorem mem_toList (s : Set K) (k : K) : k ∈ s.toList ↔ s.contains k = true := by
  simp only [toList, List.mem_map, contains, Tree.contains]
  constructor
  · rintro ⟨⟨k', v⟩, h, rfl⟩
    rw [(Tree.mem_toList s.wf k' v).mp h]; rfl
  · intro h
    cases hf : s.tree.find? k with
    | none => rw [hf] at h; cases h
    | some v => exact ⟨(k, v), (Tree.mem_toList s.wf k v).mpr hf, rfl⟩

omit [RuntimeFaithful K] in
/-- **Hash.** Sets with the same elements have the same hash, whatever
`keyHash` and `combine` are: they are the same tree. -/
theorem hash_eq_of_contains_eq (keyHash : K → UInt64) (combine : UInt64 → UInt64 → UInt64)
    {s t : Set K} (h : ∀ k, s.contains k = t.contains k) :
    s.hash keyHash combine = t.hash keyHash combine := by
  rw [ext h]

omit [RuntimeFaithful K] in
theorem toList_nodup (s : Set K) : s.toList.Nodup :=
  Tree.toList_keys_distinct s.wf

omit [RuntimeFaithful K] in
theorem size_eq_length_toList (s : Set K) : s.size = s.toList.length := by
  simp [size, toList, Tree.size_eq_length_toList]

omit [RuntimeFaithful K] in
theorem fold_eq_foldl {β : Type} (f : β → K → β) (init : β) (s : Set K) :
    s.fold f init = s.toList.foldl f init := by
  simp only [fold, toList, Tree.fold_eq_foldl, List.foldl_map]

omit [RuntimeFaithful K] in
/-- `singleton?` gives the element of a set with exactly one. -/
theorem singleton?_eq_some_iff {s : Set K} {k : K} : s.singleton? = some k ↔ s.toList = [k] := by
  obtain ⟨t, w⟩ := s
  simp only [singleton?, toList]
  cases t with
  | nil => simp [leafKey?, Tree.toList]
  | leaf k' v => simp [leafKey?, Tree.toList]
  | br p m l r =>
    -- Both children of a well-formed branch hold a key, so it has two.
    obtain ⟨k1, v1, h1⟩ := exists_find w.left w.left_ne_nil
    obtain ⟨k2, v2, h2⟩ := exists_find w.right w.right_ne_nil
    have m1 := (Tree.mem_toList w.left k1 v1).mpr h1
    have m2 := (Tree.mem_toList w.right k2 v2).mpr h2
    simp only [leafKey?, reduceCtorEq, false_iff, Tree.toList, List.map_append]
    intro h
    cases hl : l.toList with
    | nil => rw [hl] at m1; cases m1
    | cons a as =>
      cases hr : r.toList with
      | nil => rw [hr] at m2; cases m2
      | cons b bs => simp [hl, hr] at h

end Set

end LeanSparta
