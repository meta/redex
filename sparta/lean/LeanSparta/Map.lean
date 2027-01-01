/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Contracts
import LeanSparta.Tree.Filter
import LeanSparta.Tree.Fold
import LeanSparta.Tree.Shared

/-!
# Patricia-tree maps

`Map K α d` is Sparta's `PatriciaTreeMap`: a map from keys `K` to values
`α` in which every key not stored maps to the default `d`, and `d` itself is
never stored. Its operations are Sparta's, and each compiles to the plain
tree operation its theorems are about. They take none of Sparta's shortcuts
for shared subtrees, which give the same trees (`LeanSparta.Tree.Shared`).
Each combining operation takes, as proof arguments, the conditions of
`LeanSparta.Contracts` that `PatriciaTreeMap.h` states for it, and `leq`
takes the reflexivity of the value order. The operations here do not use
these proofs: the conditions are the contract of Sparta's C++ operations,
so a caller that proves them meets that contract.

The theorems give the value of every key after each operation. `get` is
Sparta's `at`; `find?` is `none` exactly for the keys that map to `d`
(`find?_eq_none_iff`). Values are compared with Lean's equality
(`[LawfulBEq α]`), where Sparta uses the value interface's `equals`.
-/

namespace LeanSparta

open Tree

structure Map (K α : Type) [PatriciaKey K] (d : α) where
  tree : Tree K α
  wf : tree.WF
  noDefault : tree.AllV (· ≠ d)

namespace Map

variable {K α : Type} [PatriciaKey K] [BEq α] [LawfulBEq α] {d : α}

/-- The value to store for `v`: none for the default; Sparta's
`keep_if_non_default`. -/
private def keep (d v : α) : Option α := if v == d then none else some v

private theorem keep_ne {v w : α} (h : keep d v = some w) : w ≠ d := by
  unfold keep at h
  split at h
  · cases h
  · next hv => cases h; simpa using hv

private theorem getD_keep (v : α) : (keep d v).getD d = v := by
  unfold keep
  split
  · next h => exact (eq_of_beq h).symm
  · rfl

/-- A well-formed tree that stores no default value is a map. -/
private def ofTree (t : Tree K α) (w : t.WF) (h : ∀ k v, t.find? k = some v → v ≠ d) : Map K α d :=
  ⟨t, w, AllV_of_find w h⟩

/-- The map that gives every key the default. -/
def empty : Map K α d := ⟨.nil, trivial, trivial⟩

instance : Inhabited (Map K α d) := ⟨empty⟩

/-- Whether the map gives every key the default; Sparta's `empty()`. -/
def isEmpty (m : Map K α d) : Bool :=
  match m.tree with
  | .nil => true
  | _ => false

/-- The value stored for `k`, or `none` for a key that maps to `d`. -/
def find? (m : Map K α d) (k : K) : Option α := m.tree.find? k

/-- The value of `k`; Sparta's `at`. -/
def get (m : Map K α d) (k : K) : α := (m.find? k).getD d

omit [BEq α] [LawfulBEq α] in
theorem find?_ne_default {m : Map K α d} {k : K} {v : α} (h : m.find? k = some v) : v ≠ d :=
  m.noDefault.find_some h

omit [BEq α] [LawfulBEq α] in
/-- **`find?` and `get`.** `find?` is `none` exactly for the keys that map to
the default. -/
theorem find?_eq_none_iff {m : Map K α d} {k : K} : m.find? k = none ↔ m.get k = d := by
  simp only [get]
  cases h : m.find? k with
  | none => simp
  | some v => simpa using find?_ne_default h

omit [BEq α] [LawfulBEq α] in
/-- Maps that agree on `get` at a key agree on `find?` there. -/
private theorem find?_eq_of_get_eq {m n : Map K α d} {k : K} (h : m.get k = n.get k) :
    m.find? k = n.find? k := by
  cases hm : m.find? k <;> cases hn : n.find? k
  · rfl
  · rw [find?_eq_none_iff.mp hm] at h
    exact absurd (by simpa [get, hn] using h.symm) (find?_ne_default hn)
  · rw [find?_eq_none_iff.mp hn] at h
    exact absurd (by simpa [get, hm] using h) (find?_ne_default hm)
  · simp only [get, hm, hn, Option.getD_some] at h
    rw [h]

omit [BEq α] [LawfulBEq α] in
@[simp] theorem get_empty (k : K) : (empty : Map K α d).get k = d := rfl

omit [BEq α] [LawfulBEq α] in
theorem isEmpty_iff {m : Map K α d} : m.isEmpty = true ↔ ∀ k, m.get k = d := by
  obtain ⟨t, w, hd⟩ := m
  cases t with
  | nil => simp [isEmpty, get, find?, Tree.find?]
  | leaf k v =>
    simp only [isEmpty, Bool.false_eq_true, false_iff]
    intro h
    exact hd (by simpa [get, find?, Tree.find?] using h k)
  | br p m l r =>
    simp only [isEmpty, Bool.false_eq_true, false_iff]
    intro h
    obtain ⟨k, v, hk⟩ := exists_find w br_ne_nil
    exact hd.find_some hk (by simpa [get, find?, hk] using h k)

/-! ## Updates -/

private theorem update_noDefault (g : α → α) (k : K) (m : Map K α d) (k' : K) (v : α)
    (h : (alter (fun o => keep d (g (o.getD d))) k m.tree).find? k' = some v) : v ≠ d := by
  rw [find?_alter _ _ m.wf] at h
  split at h
  · exact keep_ne h
  · exact find?_ne_default h

/-- `update g k`: the value of `k` becomes `g` of its old value; Sparta's
`update`. -/
def update (g : α → α) (k : K) (m : Map K α d) : Map K α d :=
  ofTree (alter (fun o => keep d (g (o.getD d))) k m.tree) (WF_alter _ _ m.wf)
    (update_noDefault g k m)

/-- Sparta's `insert_or_assign`; assigning the default removes the key. -/
def insertOrAssign (k : K) (v : α) (m : Map K α d) : Map K α d := m.update (fun _ => v) k

/-- Sparta's `remove`. -/
def remove (k : K) (m : Map K α d) : Map K α d := m.update (fun _ => d) k

theorem get_update (g : α → α) (k : K) (m : Map K α d) (k' : K) :
    (m.update g k).get k' = if k' = k then g (m.get k) else m.get k' := by
  simp only [update, ofTree, get, find?]
  rw [find?_alter _ _ m.wf]
  split
  · exact getD_keep _
  · rfl

theorem get_insertOrAssign (k : K) (v : α) (m : Map K α d) (k' : K) :
    (m.insertOrAssign k v).get k' = if k' = k then v else m.get k' :=
  get_update _ k m k'

theorem get_remove (k : K) (m : Map K α d) (k' : K) :
    (m.remove k).get k' = if k' = k then d else m.get k' :=
  get_update _ k m k'

/-! ## Combining two maps -/

private theorem unionWith_noDefault (f : α → α → α) (m n : Map K α d) (k : K) (v : α)
    (h : (union (fun a b => keep d (f a b)) m.tree n.tree).find? k = some v) : v ≠ d := by
  rw [find?_union _ m.wf n.wf] at h
  cases hm : m.tree.find? k <;> cases hn : n.tree.find? k <;>
    simp only [hm, hn, unionOpt] at h
  · cases h
  · cases h; exact find?_ne_default hn
  · cases h; exact find?_ne_default hm
  · exact keep_ne h

/-- Sparta's `union_with`, for a combining function that is idempotent and
has the default as its identity. -/
def unionWith (f : α → α → α) (_hf : Idempotent f) (_hid : DefaultIsIdentity d f)
    (m n : Map K α d) : Map K α d :=
  ofTree (union (fun a b => keep d (f a b)) m.tree n.tree) (WF_union _ m.wf n.wf)
    (unionWith_noDefault f m n)

/-- **Union.** With the default as the identity of `f`, the union maps every
key to `f` of its two values. -/
theorem get_unionWith {f : α → α → α} (hf : Idempotent f) (hid : DefaultIsIdentity d f)
    (m n : Map K α d) (k : K) :
    (m.unionWith f hf hid n).get k = f (m.get k) (n.get k) := by
  simp only [unionWith, ofTree, get, find?]
  rw [find?_union _ m.wf n.wf]
  cases m.tree.find? k <;> cases n.tree.find? k <;>
    simp [unionOpt, getD_keep, (hid _).1, (hid _).2]

private theorem intersectionWith_noDefault (f : α → α → α) (m n : Map K α d) (k : K) (v : α)
    (h : (inter (fun a b => keep d (f a b)) m.tree n.tree).find? k = some v) : v ≠ d := by
  rw [find?_inter _ m.wf n.wf] at h
  cases hm : m.tree.find? k <;> cases hn : n.tree.find? k <;>
    simp only [hm, hn, interOpt] at h
  all_goals first | cases h | exact keep_ne h

/-- Sparta's `intersection_with`, for an idempotent combining function. -/
def intersectionWith (f : α → α → α) (_hf : Idempotent f) (m n : Map K α d) :
    Map K α d :=
  ofTree (inter (fun a b => keep d (f a b)) m.tree n.tree) (WF_inter _ m.wf n.wf)
    (intersectionWith_noDefault f m n)

/-- **Intersection.** A key held by both maps gets `f` of its two values;
every other key gets the default. -/
theorem get_intersectionWith {f : α → α → α} (hf : Idempotent f) (m n : Map K α d) (k : K) :
    (m.intersectionWith f hf n).get k =
      match m.find? k, n.find? k with
      | some a, some b => f a b
      | _, _ => d := by
  simp only [intersectionWith, ofTree, get, find?]
  rw [find?_inter _ m.wf n.wf]
  cases m.tree.find? k <;> cases n.tree.find? k <;> simp [interOpt, getD_keep]

private theorem differenceWith_noDefault (f : α → α → α) (m n : Map K α d) (k : K) (v : α)
    (h : (diff (fun a b => keep d (f a b)) m.tree n.tree).find? k = some v) : v ≠ d := by
  rw [find?_diff _ m.wf n.wf] at h
  cases hm : m.tree.find? k <;> cases hn : n.tree.find? k <;>
    simp only [hm, hn, diffOpt] at h
  · cases h
  · cases h
  · cases h; exact find?_ne_default hm
  · exact keep_ne h

/-- Sparta's `difference_with`, for a combining function with `f x x` and
`f d x` the default. -/
def differenceWith (f : α → α → α) (_hf : SelfDiffIsDefault d f) (_habs : DefaultAbsorbs d f)
    (m n : Map K α d) : Map K α d :=
  ofTree (diff (fun a b => keep d (f a b)) m.tree n.tree) (WF_diff _ m.wf n.wf)
    (differenceWith_noDefault f m n)

/-- **Difference.** A key held by the left map only keeps its value, a key
held by both gets `f` of its two values, and every other key gets the
default. -/
theorem get_differenceWith {f : α → α → α} (hf : SelfDiffIsDefault d f)
    (habs : DefaultAbsorbs d f) (m n : Map K α d) (k : K) :
    (m.differenceWith f hf habs n).get k =
      match m.find? k, n.find? k with
      | some a, none => a
      | some a, some b => f a b
      | none, _ => d := by
  simp only [differenceWith, ofTree, get, find?]
  rw [find?_diff _ m.wf n.wf]
  cases m.tree.find? k <;> cases n.tree.find? k <;> simp [diffOpt, getD_keep]

/-! ## Comparing maps -/

/-- Sparta's `leq`, for a default that is the bottom or the top of the
value order `le` (`kind`), which must be reflexive. -/
def leq (le : α → α → Bool) (_hle : ∀ x, le x x = true) (kind : DefaultKind)
    (m n : Map K α d) : Bool :=
  Tree.leq le kind m.tree n.tree

omit [BEq α] [LawfulBEq α] in
theorem leq_iff (le : α → α → Bool) (hle : ∀ x, le x x = true) (kind : DefaultKind)
    (m n : Map K α d) :
    m.leq le hle kind n = true ↔ ∀ k, leqOpt le kind (m.find? k) (n.find? k) = true := by
  unfold leq find?
  exact leq_spec le kind m.wf n.wf

omit [BEq α] [LawfulBEq α] in
/-- **`leq` by values.** When the default is the top, every other value is
below it and it is below no other value; when it is the bottom, the other
way around. Then `leq` compares the value of every key. -/
theorem leq_iff_get (le : α → α → Bool) (hle : ∀ x, le x x = true) (kind : DefaultKind)
    (hd : ∀ x, x ≠ d → le x d = (kind == .top) ∧ le d x = (kind == .bottom))
    (m n : Map K α d) :
    m.leq le hle kind n = true ↔ ∀ k, le (m.get k) (n.get k) = true := by
  rw [leq_iff]
  refine forall_congr' fun k => ?_
  simp only [get]
  cases hm : m.find? k <;> cases hn : n.find? k <;> simp only [leqOpt, Option.getD_none,
    Option.getD_some, hle]
  · rw [(hd _ (find?_ne_default hn)).2]
  · rw [(hd _ (find?_ne_default hm)).1]

/-- Sparta's `equals`. -/
def equals (m n : Map K α d) : Bool := equal (· == ·) m.tree n.tree

theorem equals_iff (m n : Map K α d) : m.equals n = true ↔ ∀ k, m.get k = n.get k := by
  unfold equals
  rw [equal_spec (· == ·) (fun a b => beq_iff_eq) m.wf n.wf]
  exact ⟨fun h k => by simp [get, find?, h k], fun h k => find?_eq_of_get_eq (h k)⟩

omit [BEq α] [LawfulBEq α] in
/-- **Same contents, same map.** Two maps that give every key the same value
are the same map: the same tree. -/
theorem ext {m n : Map K α d} (h : ∀ k, m.get k = n.get k) : m = n := by
  have same_tree : m.tree = n.tree :=
    Tree.ext m.wf n.wf fun k => find?_eq_of_get_eq (h k)
  cases m
  cases n
  cases same_tree
  rfl

/-- **Equal maps.** `equals` answers `true` exactly for the same map. -/
theorem equals_iff_eq (m n : Map K α d) : m.equals n = true ↔ m = n :=
  (equals_iff m n).trans ⟨ext, fun h k => by rw [h]⟩

/-- Equality of maps, decided by `equals`. -/
instance : DecidableEq (Map K α d) := fun m n => decidable_of_bool (m.equals n) (equals_iff_eq m n)

/-! ## Transforming and filtering -/

private theorem transform_noDefault (g : α → α) (m : Map K α d) (k : K) (v : α)
    (h : (Tree.transform (fun v => keep d (g v)) m.tree).find? k = some v) : v ≠ d := by
  rw [find?_transform _ m.wf] at h
  cases hm : m.tree.find? k <;> simp only [hm, Option.bind] at h
  · cases h
  · exact keep_ne h

/-- Sparta's `transform`: every stored value `v` becomes `g v`, and a key
whose new value is the default is removed. A key that maps to the default
keeps it, whatever `g d` is. -/
def transform (g : α → α) (m : Map K α d) : Map K α d :=
  ofTree (Tree.transform (fun v => keep d (g v)) m.tree) (WF_transform _ m.wf)
    (transform_noDefault g m)

theorem get_transform (g : α → α) (m : Map K α d) (k : K) :
    (m.transform g).get k = match m.find? k with
      | some v => g v
      | none => d := by
  simp only [transform, ofTree, get, find?]
  rw [find?_transform _ m.wf]
  cases m.tree.find? k <;> simp [getD_keep]

/-- Sparta's `filter`: keeps the bindings `pred` accepts. -/
def filter (pred : K → α → Bool) (m : Map K α d) : Map K α d :=
  ofTree (Tree.filter pred m.tree) (WF_filter _ m.wf)
    (by
      intro k v h
      rw [find?_filter _ m.wf] at h
      cases hm : m.tree.find? k <;> simp only [hm] at h
      · cases h
      · simp only [Option.filter] at h
        split at h
        · cases h; exact find?_ne_default hm
        · cases h)

omit [BEq α] [LawfulBEq α] in
theorem find?_filter (pred : K → α → Bool) (m : Map K α d) (k : K) :
    (m.filter pred).find? k = (m.find? k).filter (pred k) :=
  Tree.find?_filter _ m.wf k

omit [BEq α] [LawfulBEq α] in
theorem get_filter (pred : K → α → Bool) (m : Map K α d) (k : K) :
    (m.filter pred).get k = if pred k (m.get k) then m.get k else d := by
  simp only [get, find?_filter]
  -- A missing key gives `d` either way.
  have getD_filter : ∀ o : Option α,
      (o.filter (pred k)).getD d = if pred k (o.getD d) then o.getD d else d := by
    intro o
    cases o with
    | none => simp
    | some v => by_cases hp : pred k v <;> simp [Option.filter, hp]
  exact getD_filter _

/-- Sparta's `erase_all_matching`: removes every key that shares a bit with
`keyMask`. -/
def eraseAllMatching (keyMask : K) (m : Map K α d) : Map K α d :=
  ofTree (eraseMatching keyMask m.tree) (WF_eraseMatching _ m.wf)
    (by
      intro k v h
      rw [find?_eraseMatching _ m.wf] at h
      split at h
      · exact find?_ne_default h
      · cases h)

omit [BEq α] [LawfulBEq α] in
theorem find?_eraseAllMatching (keyMask : K) (m : Map K α d) (k : K) :
    (m.eraseAllMatching keyMask).find? k =
      if keyMask &&& k = 0 then m.find? k else none :=
  find?_eraseMatching _ m.wf k

omit [BEq α] [LawfulBEq α] in
theorem get_eraseAllMatching (keyMask : K) (m : Map K α d) (k : K) :
    (m.eraseAllMatching keyMask).get k = if keyMask &&& k = 0 then m.get k else d := by
  simp only [get, find?_eraseAllMatching]
  split <;> simp

/-! ## Iteration -/

/-- The bindings in Sparta's iteration order. -/
def toList (m : Map K α d) : List (K × α) := m.tree.toList

/-- The number of keys that do not map to the default. -/
def size (m : Map K α d) : Nat := m.tree.size

/-- Sparta's `visit`, as a fold in iteration order. -/
def fold {β : Type} (f : β → K → α → β) (init : β) (m : Map K α d) : β := m.tree.fold f init

omit [BEq α] [LawfulBEq α] in
theorem mem_toList (m : Map K α d) (k : K) (v : α) :
    (k, v) ∈ m.toList ↔ m.find? k = some v :=
  Tree.mem_toList m.wf k v

omit [BEq α] [LawfulBEq α] in
theorem toList_keys_distinct (m : Map K α d) : (m.toList.map Prod.fst).Nodup :=
  Tree.toList_keys_distinct m.wf

omit [BEq α] [LawfulBEq α] in
theorem size_eq_length_toList (m : Map K α d) : m.size = m.toList.length :=
  Tree.size_eq_length_toList m.tree

omit [BEq α] [LawfulBEq α] in
theorem fold_eq_foldl {β : Type} (f : β → K → α → β) (init : β) (m : Map K α d) :
    m.fold f init = m.toList.foldl (fun acc kv => f acc kv.1 kv.2) init :=
  Tree.fold_eq_foldl f init m.tree

/-- Whether some stored binding satisfies `pred`. A key that maps to the
default has no stored binding, so it does not count. -/
def any (pred : K → α → Bool) (m : Map K α d) : Bool := m.tree.any pred

omit [BEq α] [LawfulBEq α] in
/-- **Some stored binding.** `any` answers `true` exactly when a stored
binding satisfies `pred`. -/
theorem any_iff (pred : K → α → Bool) (m : Map K α d) :
    m.any pred = true ↔ ∃ k v, m.find? k = some v ∧ pred k v = true := by
  rw [any, Tree.any_eq_toList_any, List.any_eq_true]
  simp only [Prod.exists, Tree.mem_toList m.wf, find?]

end Map

end LeanSparta
