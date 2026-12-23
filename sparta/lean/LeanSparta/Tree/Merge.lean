/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Tree.WF

/-!
# Union, intersection and difference

Each operation is specified by the value of every key in its result, in
terms of the values in its operands, and keeps the shape invariant.

The three operations walk two trees in the same way and differ only in how
they combine the values of one key, so their proofs share the steps below:
`MergeOk c s t r` says that `r` combines `s` and `t` key by key with `c`,
and one step lemma covers each shape the walk meets (equal branch headers,
one branch nested in a child of the other, a leaf). A step that keeps or
drops a child the other tree does not reach takes the one law it needs about
`c`: keeping needs `c x none = x`, dropping needs `c x none = none`. The
mirror cases, where the branch is the right operand, come from swapping the
operands (`MergeOk.swap`). What is left in each operation is the choice of
step for each case, its empty trees, and two branches that do not overlap.
-/

namespace LeanSparta.Tree

open PatriciaKey

variable {K α : Type} [PatriciaKey K]

/-! ## How the operations combine one key -/

@[simp] theorem unionOpt_none_left (f : α → α → Option α) (y : Option α) :
    unionOpt f none y = y := by cases y <;> rfl

@[simp] theorem unionOpt_none_right (f : α → α → Option α) (x : Option α) :
    unionOpt f x none = x := by cases x <;> rfl

@[simp] theorem interOpt_none_left (f : α → α → Option α) (y : Option α) :
    interOpt f none y = none := by cases y <;> rfl

@[simp] theorem interOpt_none_right (f : α → α → Option α) (x : Option α) :
    interOpt f x none = none := by cases x <;> rfl

@[simp] theorem diffOpt_none_left (f : α → α → Option α) (y : Option α) :
    diffOpt f none y = none := by cases y <;> rfl

@[simp] theorem diffOpt_none_right (f : α → α → Option α) (x : Option α) :
    diffOpt f x none = x := by cases x <;> rfl

theorem unionOpt_disj (f : α → α → Option α) {x y : Option α}
    (h : x = none ∨ y = none) : unionOpt f x y = x.or y := by
  cases x <;> cases y <;> simp_all [unionOpt]

/-! ## The shared steps

The steps are stated for a branch as the left operand; `MergeOk.swap`
gives the ones for a branch on the right. -/

/-- What a merge guarantees: `r` is well-formed, its value at each key is
`c` of the operands' values there, and it holds no key that a property of
both operands' keys rules out. The last part is what lets a step above show
that the result's keys still fit their branch. -/
structure MergeOk (c : Option α → Option α → Option α) (s t r : Tree K α) : Prop where
  wf : WF r
  find : ∀ k, r.find? k = c (s.find? k) (t.find? k)
  all : ∀ P : K → Prop, AllKeys P s → AllKeys P t → AllKeys P r

/-- A merge read from the other side, with `c`'s arguments swapped. -/
theorem MergeOk.swap {c : Option α → Option α → Option α} {s t r : Tree K α}
    (h : MergeOk c s t r) : MergeOk (fun x y => c y x) t s r :=
  ⟨h.wf, h.find, fun P ht hs => h.all P hs ht⟩

/-- Equal branch headers: the children merge in pairs. -/
theorem MergeOk.same_header {c : Option α → Option α → Option α} {p m : K}
    {s0 s1 t0 t1 l r : Tree K α} (ws : WF (.br p m s0 s1)) (wt : WF (.br p m t0 t1))
    (hl : MergeOk c s0 t0 l) (hr : MergeOk c s1 t1 r) :
    MergeOk c (.br p m s0 s1) (.br p m t0 t1) (mkBr p m l r) := by
  have a0 := hl.all _ ws.left_keys wt.left_keys
  have a1 := hr.all _ ws.right_keys wt.right_keys
  refine ⟨WF_mkBr ws.isBit ws.prefix hl.wf hr.wf a0 a1, fun k => ?_,
    fun P hs ht => AllKeys_mkBr (hl.all P hs.1 ht.1) (hr.all P hs.2 ht.2)⟩
  rw [find?_mkBr (a0.imp fun _ h => h.2) (a1.imp fun _ h => h.2), hl.find, hr.find]
  by_cases hk : k &&& m = 0 <;> simp [hk, find?]

/-- The other tree lies in the left child, and `c` keeps a value the other
tree does not hold (`c x none = x`), so the right child survives as it is. -/
theorem MergeOk.mkBr_left {c : Option α → Option α → Option α} {p m : K}
    {s0 s1 t l : Tree K α} (hl : MergeOk c s0 t l) (hc : ∀ x, c x none = x)
    (ws : WF (.br p m s0 s1)) (ht : AllKeys (InLeft p m) t) :
    MergeOk c (.br p m s0 s1) t (mkBr p m l s1) := by
  have a0 := hl.all _ ws.left_keys ht
  refine ⟨WF_mkBr ws.isBit ws.prefix hl.wf ws.right a0 ws.right_keys, fun k => ?_,
    fun P hs htP => AllKeys_mkBr (hl.all P hs.1 htP) hs.2⟩
  rw [find?_mkBr (a0.imp fun _ h => h.2) (ws.right_keys.imp fun _ h => h.2), hl.find]
  by_cases hk : k &&& m = 0
  · simp [hk, find?]
  · have hnone : t.find? k = none := find?_eq_none_of_AllKeys (ht.imp fun _ h => h.2) hk
    simp [hk, find?, hnone, hc]

/-- The other tree lies in the right child, and the left child survives. -/
theorem MergeOk.mkBr_right {c : Option α → Option α → Option α} {p m : K}
    {s0 s1 t r : Tree K α} (hr : MergeOk c s1 t r) (hc : ∀ x, c x none = x)
    (ws : WF (.br p m s0 s1)) (ht : AllKeys (InRight p m) t) :
    MergeOk c (.br p m s0 s1) t (mkBr p m s0 r) := by
  have a1 := hr.all _ ws.right_keys ht
  refine ⟨WF_mkBr ws.isBit ws.prefix ws.left hr.wf ws.left_keys a1, fun k => ?_,
    fun P hs htP => AllKeys_mkBr hs.1 (hr.all P hs.2 htP)⟩
  rw [find?_mkBr (ws.left_keys.imp fun _ h => h.2) (a1.imp fun _ h => h.2), hr.find]
  by_cases hk : k &&& m = 0
  · have hnone : t.find? k = none :=
      find?_eq_none_of_AllKeys (ht.imp fun _ h => h.2) (by simpa using hk)
    simp [hk, find?, hnone, hc]
  · simp [hk, find?]

/-- The other tree lies in the left child, and `c` drops a value the other
tree does not hold (`c x none = none`), so only the left merge remains. -/
theorem MergeOk.left {c : Option α → Option α → Option α} {p m : K}
    {s0 s1 t l : Tree K α} (hl : MergeOk c s0 t l) (hc : ∀ x, c x none = none)
    (ht : AllKeys (InLeft p m) t) :
    MergeOk c (.br p m s0 s1) t l := by
  refine ⟨hl.wf, fun k => ?_, fun P hs htP => hl.all P hs.1 htP⟩
  rw [hl.find]
  by_cases hk : k &&& m = 0
  · simp [hk, find?]
  · have hnone : t.find? k = none := find?_eq_none_of_AllKeys (ht.imp fun _ h => h.2) hk
    simp [hnone, hc]

/-- The other tree lies in the right child, and only the right merge
remains. -/
theorem MergeOk.right {c : Option α → Option α → Option α} {p m : K}
    {s0 s1 t r : Tree K α} (hr : MergeOk c s1 t r) (hc : ∀ x, c x none = none)
    (ht : AllKeys (InRight p m) t) :
    MergeOk c (.br p m s0 s1) t r := by
  refine ⟨hr.wf, fun k => ?_, fun P hs htP => hr.all P hs.2 htP⟩
  rw [hr.find]
  by_cases hk : k &&& m = 0
  · have hnone : t.find? k = none :=
      find?_eq_none_of_AllKeys (ht.imp fun _ h => h.2) (by simpa using hk)
    simp [hnone, hc]
  · simp [hk, find?]

/-- The left operand is one binding: the result holds at most that key, with
`c` of the two values, because `c` drops a key the left tree does not hold. -/
theorem MergeOk.leaf {c : Option α → Option α → Option α} {k : K} {a : α} {t : Tree K α}
    (hc : ∀ y, c none y = none) :
    MergeOk c (.leaf k a) t (ofOpt k (c (some a) (t.find? k))) := by
  refine ⟨WF_ofOpt _ _, fun k' => ?_, fun P hs _ => AllKeys_ofOpt _ _ fun _ => hs⟩
  rw [find?_ofOpt]
  by_cases h : k' = k
  · subst h; simp [find?]
  · simp [h, find?, hc]

/-- The right operand is one binding, and `c` keeps every other key, so the
merge updates that one key of the left tree. -/
theorem MergeOk.alter_leaf {c : Option α → Option α → Option α} {s : Tree K α}
    {k : K} {b : α} (ws : WF s) (hc : ∀ x, c x none = x) :
    MergeOk c s (.leaf k b) (alter (fun o => c o (some b)) k s) := by
  refine ⟨WF_alter _ _ ws, fun k' => ?_,
    fun P hs ht => AllKeys_alter (P := P) (Or.inl ht) hs⟩
  rw [find?_alter _ _ ws]
  by_cases h : k' = k <;> simp [h, find?, hc]

/-! ## Union -/

theorem union_ok (f : α → α → Option α) (s t : Tree K α) :
    WF s → WF t → MergeOk (unionOpt f) s t (union f s t) := by
  fun_induction union f s t with
  | case1 t =>
    intro _ wt
    exact ⟨wt, fun k => by simp [find?], fun _ _ ht => ht⟩
  | case2 s _ =>
    intro ws _
    exact ⟨ws, fun k => by simp [find?], fun _ hs _ => hs⟩
  | case3 s k b _ =>
    intro ws _
    exact MergeOk.alter_leaf ws (unionOpt_none_right f)
  | case4 k a t _ _ =>
    intro _ wt
    -- the leaf is on the left: swap the operands of `alter_leaf`
    exact (MergeOk.alter_leaf (c := fun x y => unionOpt f y x) wt
      (unionOpt_none_left f)).swap
  | case5 p m s0 s1 q n t0 t1 h ih0 ih1 =>
    intro ws wt
    obtain ⟨rfl, rfl⟩ := h
    exact MergeOk.same_header ws wt (ih0 ws.left wt.left) (ih1 ws.right wt.right)
  | case6 p m s0 s1 q n t0 t1 _ h hz ih =>
    intro ws wt
    exact (ih ws.left wt).mkBr_left (unionOpt_none_right f) ws
      (AllKeys_sub_left wt ws.isBit h hz)
  | case7 p m s0 s1 q n t0 t1 _ h hz ih =>
    intro ws wt
    exact (ih ws.right wt).mkBr_right (unionOpt_none_right f) ws
      (AllKeys_sub_right wt ws.isBit h hz)
  | case8 p m s0 s1 q n t0 t1 _ _ h hz ih =>
    intro ws wt
    -- the branch is on the right, so swap, merge, and swap back
    exact ((ih ws wt.left).swap.mkBr_left (unionOpt_none_left f) wt
      (AllKeys_sub_left ws wt.isBit h hz)).swap
  | case9 p m s0 s1 q n t0 t1 _ _ h hz ih =>
    intro ws wt
    exact ((ih ws wt.right).swap.mkBr_right (unionOpt_none_left f) wt
      (AllKeys_sub_right ws wt.isBit h hz)).swap
  | case10 p m s0 s1 q n t0 t1 h1 h2 h3 =>
    intro ws wt
    have jo := joinOk_br_br ws wt h1 h2 h3
    refine ⟨jo.wf, fun k => ?_, fun P hs ht => AllKeys_join hs ht⟩
    rw [(jo.find k).2, unionOpt_disj f (jo.find k).1]

/-- The main theorem: lookup of a union. -/
theorem find?_union (f : α → α → Option α) {s t : Tree K α} (ws : WF s) (wt : WF t)
    (k : K) : (union f s t).find? k = unionOpt f (s.find? k) (t.find? k) :=
  (union_ok f s t ws wt).find k

theorem WF_union (f : α → α → Option α) {s t : Tree K α} (ws : WF s) (wt : WF t) :
    WF (union f s t) :=
  (union_ok f s t ws wt).wf

/-! ## Intersection -/

theorem inter_ok (f : α → α → Option α) (s t : Tree K α) :
    WF s → WF t → MergeOk (interOpt f) s t (inter f s t) := by
  fun_induction inter f s t with
  | case1 t =>
    intro _ _
    exact ⟨trivial, fun k => by simp [find?], fun _ _ _ => trivial⟩
  | case2 s _ =>
    intro _ _
    exact ⟨trivial, fun k => by simp [find?], fun _ _ _ => trivial⟩
  | case3 k a t _ =>
    intro _ _
    exact MergeOk.leaf (interOpt_none_left f)
  | case4 s k b _ _ =>
    intro _ _
    exact (MergeOk.leaf (c := fun x y => interOpt f y x)
      (interOpt_none_right f)).swap
  | case5 p m s0 s1 q n t0 t1 h ih0 ih1 =>
    intro ws wt
    obtain ⟨rfl, rfl⟩ := h
    exact MergeOk.same_header ws wt (ih0 ws.left wt.left) (ih1 ws.right wt.right)
  | case6 p m s0 s1 q n t0 t1 _ h hz ih =>
    intro ws wt
    exact (ih ws.left wt).left (interOpt_none_right f) (AllKeys_sub_left wt ws.isBit h hz)
  | case7 p m s0 s1 q n t0 t1 _ h hz ih =>
    intro ws wt
    exact (ih ws.right wt).right (interOpt_none_right f) (AllKeys_sub_right wt ws.isBit h hz)
  | case8 p m s0 s1 q n t0 t1 _ _ h hz ih =>
    intro ws wt
    exact ((ih ws wt.left).swap.left (interOpt_none_left f)
      (AllKeys_sub_left ws wt.isBit h hz)).swap
  | case9 p m s0 s1 q n t0 t1 _ _ h hz ih =>
    intro ws wt
    exact ((ih ws wt.right).swap.right (interOpt_none_left f)
      (AllKeys_sub_right ws wt.isBit h hz)).swap
  | case10 p m s0 s1 q n t0 t1 h1 h2 h3 =>
    intro ws wt
    have jo := joinOk_br_br ws wt h1 h2 h3
    refine ⟨trivial, fun k => ?_, fun _ _ _ => trivial⟩
    rcases (jo.find k).1 with h | h <;> rw [h] <;> simp [find?]

theorem find?_inter (f : α → α → Option α) {s t : Tree K α} (ws : WF s) (wt : WF t)
    (k : K) : (inter f s t).find? k = interOpt f (s.find? k) (t.find? k) :=
  (inter_ok f s t ws wt).find k

theorem WF_inter (f : α → α → Option α) {s t : Tree K α} (ws : WF s) (wt : WF t) :
    WF (inter f s t) :=
  (inter_ok f s t ws wt).wf

/-! ## Difference -/

theorem diff_ok (f : α → α → Option α) (s t : Tree K α) :
    WF s → WF t → MergeOk (diffOpt f) s t (diff f s t) := by
  fun_induction diff f s t with
  | case1 t =>
    intro _ _
    exact ⟨trivial, fun k => by simp [find?], fun _ _ _ => trivial⟩
  | case2 s _ =>
    intro ws _
    exact ⟨ws, fun k => by simp [find?], fun _ hs _ => hs⟩
  | case3 k a t _ =>
    intro _ _
    exact MergeOk.leaf (diffOpt_none_left f)
  | case4 s k b _ _ =>
    intro ws _
    exact MergeOk.alter_leaf ws (diffOpt_none_right f)
  | case5 p m s0 s1 q n t0 t1 h ih0 ih1 =>
    intro ws wt
    obtain ⟨rfl, rfl⟩ := h
    exact MergeOk.same_header ws wt (ih0 ws.left wt.left) (ih1 ws.right wt.right)
  | case6 p m s0 s1 q n t0 t1 _ h hz ih =>
    intro ws wt
    exact (ih ws.left wt).mkBr_left (diffOpt_none_right f) ws
      (AllKeys_sub_left wt ws.isBit h hz)
  | case7 p m s0 s1 q n t0 t1 _ h hz ih =>
    intro ws wt
    exact (ih ws.right wt).mkBr_right (diffOpt_none_right f) ws
      (AllKeys_sub_right wt ws.isBit h hz)
  | case8 p m s0 s1 q n t0 t1 _ _ h hz ih =>
    intro ws wt
    -- a difference drops a key the left tree lacks, so the swapped merge
    -- drops the child the left tree does not reach
    exact ((ih ws wt.left).swap.left (diffOpt_none_left f)
      (AllKeys_sub_left ws wt.isBit h hz)).swap
  | case9 p m s0 s1 q n t0 t1 _ _ h hz ih =>
    intro ws wt
    exact ((ih ws wt.right).swap.right (diffOpt_none_left f)
      (AllKeys_sub_right ws wt.isBit h hz)).swap
  | case10 p m s0 s1 q n t0 t1 h1 h2 h3 =>
    intro ws wt
    have jo := joinOk_br_br ws wt h1 h2 h3
    refine ⟨ws, fun k => ?_, fun _ hs _ => hs⟩
    rcases (jo.find k).1 with h | h <;> rw [h] <;> simp

theorem find?_diff (f : α → α → Option α) {s t : Tree K α} (ws : WF s) (wt : WF t)
    (k : K) : (diff f s t).find? k = diffOpt f (s.find? k) (t.find? k) :=
  (diff_ok f s t ws wt).find k

theorem WF_diff (f : α → α → Option α) {s t : Tree K α} (ws : WF s) (wt : WF t) :
    WF (diff f s t) :=
  (diff_ok f s t ws wt).wf

end LeanSparta.Tree
