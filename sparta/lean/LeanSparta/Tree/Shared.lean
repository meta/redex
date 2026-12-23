/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Tree.Merge
import LeanSparta.Tree.Order
import LeanSparta.Tree.Canonical

/-!
# Sparta's shortcuts for shared subtrees

Sparta's trees share structure, and its operations skip work when two
subtrees are the same object in memory (`s == t` on the node pointers):

- union and intersection return `s` for `s` and `t` the same subtree, and
  difference returns the empty tree, without calling the combining function;
- `leq` and equality answer `true`;
- a write that leaves a value equal to the old one (`Value::equals`) can
  keep the old leaf, and a branch whose rebuilt children are its old ones is
  kept.

The `*S` functions here transcribe `merge_trees`, `intersect_trees`,
`diff_trees`, `update_leaf_by_key`, `update_all_leafs`, `is_tree_leq` and
`is_tree_equal` with those shortcuts. `same` stands for the pointer
comparison and `veq` for `Value::equals`. Each only needs to be sound
(`EqTestSound`): it answers `true` only for equal arguments, and may answer
`false` for any pair, which is what lets one proof cover every way the trees
happen to share nodes. For `veq` this is stronger than the C++ needs, which
is only that values comparing equal can stand for each other.

Skipping the combining function is only correct if calling it would give
the same answer. The shortcuts skip it only for subtrees of the left
operand `s`, so the law is needed only for the values `s` stores: union and
intersection need `f x x = x`, and difference needs `f x x` to be the
default (`none`). Under those laws each `*S` function returns the same tree
as the plain operation of `LeanSparta.Tree`, whose results the other files
specify. The default needs no law here: a key that only one operand holds
never reaches `f` in the plain operations (`unionOpt`, `diffOpt`).

The proofs are about the trees the operations return, not about which nodes
they share or allocate, and several of Sparta's choices of node are not
modeled:

- the binary operations of Sparta's maps never keep an existing leaf: their
  combining callback takes the leaf by value, so Sparta's check for an
  unchanged value never sees it, while the model keeps the leaf;
- Sparta's sets keep an existing leaf where the model builds a new one:
  when one operand of a union is a single leaf, the C++ keeps that leaf
  (`use_available_leaf`) whether or not the other operand holds its key;
- equality compares the hashes of set branches first, `filter` and
  `erase_all_matching` keep unchanged branches, and `is_subset_of` walks the
  trees itself; the model has none of these, and computes `is_subset_of` as
  a `leq` (`subsetS_eq`);
- Sparta's `leq` passes the key to its comparison.

The `*P` functions at the end are the plain operations, compiled to the
`*S` functions with the address comparison itself; they take the
hypotheses of these theorems as proof arguments. They are what the map
and set operations call.
-/

namespace LeanSparta.Tree

open PatriciaKey

variable {K α : Type} [PatriciaKey K]

/-- `test a b` answers `true` only when `a = b`. -/
def EqTestSound {β : Type} (test : β → β → Bool) : Prop :=
  ∀ a b, test a b = true → a = b

/-- Every value stored in the tree satisfies `P`. -/
def AllV (P : α → Prop) : Tree K α → Prop
  | .nil => True
  | .leaf _ v => P v
  | .br _ _ l r => AllV P l ∧ AllV P r

omit [PatriciaKey K] in
theorem AllV.imp {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    ∀ {t : Tree K α}, AllV P t → AllV Q t
  | .nil, _ => trivial
  | .leaf _ v, hp => h v hp
  | .br _ _ _ _, ⟨hl, hr⟩ => ⟨AllV.imp h hl, AllV.imp h hr⟩

/-- A value that `find?` returns satisfies what every stored value does. -/
theorem AllV.find_some {P : α → Prop} :
    ∀ {t : Tree K α} {k : K} {v : α}, AllV P t → t.find? k = some v → P v
  | .nil, _, _, _, h => by simp [find?] at h
  | .leaf k' v', k, v, hP, h => by
    simp only [find?] at h
    split at h
    · cases h; exact hP
    · cases h
  | .br _ m _ _, k, v, ⟨hl, hr⟩, h => by
    simp only [find?] at h
    split at h
    · exact hl.find_some h
    · exact hr.find_some h

/-- Conversely, in a well-formed tree, if every value `find?` returns
satisfies `P`, every stored value does. -/
theorem AllV_of_find {P : α → Prop} :
    ∀ {t : Tree K α}, t.WF → (∀ k v, t.find? k = some v → P v) → t.AllV P
  | .nil, _, _ => trivial
  | .leaf k v, _, h => h k v (by simp [find?])
  | .br p m l r, w, h => by
    refine ⟨AllV_of_find w.left fun k v hk => h k v ?_,
      AllV_of_find w.right fun k v hk => h k v ?_⟩
    · have hz := (AllKeys_of_find w.left_keys hk).2
      simp [find?, hz, hk]
    · have hz := (AllKeys_of_find w.right_keys hk).2
      simp [find?, hz, hk]

omit [PatriciaKey K] in
/-- Every stored value satisfies `True`: the hypothesis for an operation
whose condition holds for every value. -/
theorem AllV_true : ∀ t : Tree K α, t.AllV (fun _ => True)
  | .nil => trivial
  | .leaf _ _ => trivial
  | .br _ _ l r => ⟨AllV_true l, AllV_true r⟩

/-! ## The operations with shortcuts -/

/-- `original` when the rebuilt children are the old ones (`unchanged`),
else `rebuilt`: Sparta's `if (new_left == s0 && ...) return s;` after it
recursed into the children. -/
private def keepIf (unchanged : Bool) (original rebuilt : Tree K α) : Tree K α :=
  if unchanged then original else rebuilt

/-- The leaf `t`, `k ↦ old`, given the result `o` of a write to it: `t`
itself when the new value equals `old`, a new leaf for another value, no leaf
for `none`; Sparta's `update_leaf` on an existing leaf. It is called only on
leaves, and gives `.nil` for any other tree. -/
private def updateLeaf (veq : α → α → Bool) : Tree K α → Option α → Tree K α
  | t@(.leaf k old), some c => if veq c old then t else .leaf k c
  | _, _ => .nil

/-- `alter` that keeps the old leaf when the new value equals the old one,
and the old branch when its child comes back the same; Sparta's
`update_leaf_by_key`. -/
def alterS (same : Tree K α → Tree K α → Bool) (veq : α → α → Bool)
    (g : Option α → Option α) (k : K) : Tree K α → Tree K α
  | .nil => ofOpt k (g none)
  | t@(.leaf k' v) =>
    if k = k' then updateLeaf veq t (g (some v))
    else joinNewLeaf g k k' t
  | t@(.br p m l r) =>
    if k &&& (m - 1) = p then
      if k &&& m = 0 then
        let l' := alterS same veq g k l
        keepIf (same l' l) t (mkBr p m l' r)
      else
        let r' := alterS same veq g k r
        keepIf (same r' r) t (mkBr p m l r')
    else joinNewLeaf g k p t

/-- The leaf of `t` at `k` itself, not a copy, or `.nil` when `t` does not
hold `k`; Sparta's `clone_leaf_pointer_by_key`. -/
private def leafAt (k : K) : Tree K α → Tree K α
  | .nil => .nil
  | t@(.leaf k' _) => if k = k' then t else .nil
  | .br _ m l r => if k &&& m = 0 then leafAt k l else leafAt k r

/-- Union with Sparta's shortcuts; `merge_trees`. -/
def unionS (same : Tree K α → Tree K α → Bool) (veq : α → α → Bool)
    (f : α → α → Option α) (s t : Tree K α) : Tree K α :=
  if same s t then s else
  match s, t with
  | .nil, t => t
  | s, .nil => s
  | s, .leaf k b => alterS same veq (fun o => unionOpt f o (some b)) k s
  | .leaf k a, t => alterS same veq (fun o => unionOpt f (some a) o) k t
  | s@_hs:(.br p m s0 s1), t@_ht:(.br q n t0 t1) =>
    if m = n ∧ p = q then
      let l := unionS same veq f s0 t0
      let r := unionS same veq f s1 t1
      keepIf (same l s0 && same r s1) s
        (keepIf (same l t0 && same r t1) t (mkBr p m l r))
    else if m < n ∧ q &&& (m - 1) = p then
      if q &&& m = 0 then
        let l := unionS same veq f s0 t
        keepIf (same l s0) s (mkBr p m l s1)
      else
        let r := unionS same veq f s1 t
        keepIf (same r s1) s (mkBr p m s0 r)
    else if n < m ∧ p &&& (n - 1) = q then
      if p &&& n = 0 then
        let l := unionS same veq f s t0
        keepIf (same l t0) t (mkBr q n l t1)
      else
        let r := unionS same veq f s t1
        keepIf (same r t1) t (mkBr q n t0 r)
    else join p s q t
termination_by sizeOf s + sizeOf t
-- Each call recurses on a child of `s` or of `t`, which `_hs` and `_ht` name.
decreasing_by all_goals (simp only [_hs, _ht, Tree.br.sizeOf_spec]; omega)

/-- Intersection of `s` with the leaf `k ↦ b`, as Sparta does it: it
updates the leaf of `s` at `k`, so that `s` stays the left operand. -/
private def interLeafRight (veq : α → α → Bool) (f : α → α → Option α) (s : Tree K α)
    (k : K) (b : α) : Tree K α :=
  match leafAt k s with
  | leaf@(.leaf _ a) => updateLeaf veq leaf (f a b)
  | _ => .nil

/-- Intersection with Sparta's shortcuts; `intersect_trees`. -/
def interS (same : Tree K α → Tree K α → Bool) (veq : α → α → Bool)
    (f : α → α → Option α) (s t : Tree K α) : Tree K α :=
  if same s t then s else
  match s, t with
  | .nil, _ => .nil
  | _, .nil => .nil
  | s@(.leaf k a), t => updateLeaf veq s (interOpt f (some a) (find? t k))
  | s, .leaf k b => interLeafRight veq f s k b
  | s@_hs:(.br p m s0 s1), t@_ht:(.br q n t0 t1) =>
    if m = n ∧ p = q then
      let l := interS same veq f s0 t0
      let r := interS same veq f s1 t1
      keepIf (same l s0 && same r s1) s (mkBr p m l r)
    else if m < n ∧ q &&& (m - 1) = p then
      if q &&& m = 0 then interS same veq f s0 t
      else interS same veq f s1 t
    else if n < m ∧ p &&& (n - 1) = q then
      if p &&& n = 0 then interS same veq f s t0
      else interS same veq f s t1
    else .nil
termination_by sizeOf s + sizeOf t
-- Each call recurses on a child of `s` or of `t`, which `_hs` and `_ht` name.
decreasing_by all_goals (simp only [_hs, _ht, Tree.br.sizeOf_spec]; omega)

/-- Difference of the leaf `s`, `k ↦ a`, with `t`, as Sparta does it: `s`
itself when `t` does not hold `k`. -/
private def diffLeafLeft (veq : α → α → Bool) (f : α → α → Option α) (s : Tree K α)
    (k : K) (a : α) (t : Tree K α) : Tree K α :=
  match find? t k with
  | none => s
  | some b => updateLeaf veq s (f a b)

/-- Difference with Sparta's shortcuts; `diff_trees`. -/
def diffS (same : Tree K α → Tree K α → Bool) (veq : α → α → Bool)
    (f : α → α → Option α) (s t : Tree K α) : Tree K α :=
  if same s t then .nil else
  match s, t with
  | .nil, _ => .nil
  | s, .nil => s
  | s@(.leaf k a), t => diffLeafLeft veq f s k a t
  | s, .leaf k b => alterS same veq (fun o => diffOpt f o (some b)) k s
  | s@_hs:(.br p m s0 s1), t@_ht:(.br q n t0 t1) =>
    if m = n ∧ p = q then
      let l := diffS same veq f s0 t0
      let r := diffS same veq f s1 t1
      keepIf (same l s0 && same r s1) s (mkBr p m l r)
    else if m < n ∧ q &&& (m - 1) = p then
      if q &&& m = 0 then
        let l := diffS same veq f s0 t
        keepIf (same l s0) s (mkBr p m l s1)
      else
        let r := diffS same veq f s1 t
        keepIf (same r s1) s (mkBr p m s0 r)
    else if n < m ∧ p &&& (n - 1) = q then
      if p &&& n = 0 then diffS same veq f s t0
      else diffS same veq f s t1
    else s
termination_by sizeOf s + sizeOf t
-- Each call recurses on a child of `s` or of `t`, which `_hs` and `_ht` name.
decreasing_by all_goals (simp only [_hs, _ht, Tree.br.sizeOf_spec]; omega)

/-- `leq` with Sparta's shortcut; `is_tree_leq`. Like the C++, a nested
call compares the other tree itself, so the shortcut can fire there too. -/
def leqS (same : Tree K α → Tree K α → Bool) (le : α → α → Bool) (kind : DefaultKind)
    (s t : Tree K α) : Bool :=
  if same s t then true else
  match s, t with
  | .nil, .nil => true
  | .nil, _ => kind == .bottom
  | _, .nil => kind == .top
  | .leaf k a, .leaf k' b => k == k' && le a b
  | .leaf k a, t =>
    match kind with
    | .top => false
    | .bottom =>
      match find? t k with
      | none => false
      | some b => le a b
  | s, .leaf k b =>
    match kind with
    | .bottom => false
    | .top =>
      match find? s k with
      | none => false
      | some a => le a b
  | s@_hs:(.br p m s0 s1), t@_ht:(.br q n t0 t1) =>
    if m = n ∧ p = q then leqS same le kind s0 t0 && leqS same le kind s1 t1
    else if m < n ∧ q &&& (m - 1) = p then
      kind == .top && (if q &&& m = 0 then leqS same le kind s0 t
                       else leqS same le kind s1 t)
    else if n < m ∧ p &&& (n - 1) = q then
      kind == .bottom && (if p &&& n = 0 then leqS same le kind s t0
                          else leqS same le kind s t1)
    else false
termination_by sizeOf s + sizeOf t
-- Each call recurses on a child of `s` or of `t`, which `_hs` and `_ht` name.
decreasing_by all_goals (simp only [_hs, _ht, Tree.br.sizeOf_spec]; omega)

/-- Equality with Sparta's shortcut; `is_tree_equal`. -/
def equalS (same : Tree K α → Tree K α → Bool) (eq : α → α → Bool)
    (s t : Tree K α) : Bool :=
  if same s t then true else
  match s, t with
  | .nil, .nil => true
  | .leaf k a, .leaf k' b => k == k' && eq a b
  | .br p m l r, .br p' m' l' r' =>
    p == p' && m == m' && equalS same eq l l' && equalS same eq r r'
  | _, _ => false

/-- `transform` that keeps unchanged leaves and branches; Sparta's
`update_all_leafs`. -/
def transformS (same : Tree K α → Tree K α → Bool) (veq : α → α → Bool)
    (g : α → Option α) : Tree K α → Tree K α
  | .nil => .nil
  | t@(.leaf _ v) => updateLeaf veq t (g v)
  | t@(.br p m l r) =>
    let l' := transformS same veq g l
    let r' := transformS same veq g r
    keepIf (same l' l && same r' r) t (mkBr p m l' r')

/-! ## Each operation on a tree and itself -/

theorem union_self {f : α → α → Option α} {s : Tree K α} (ws : WF s)
    (hf : s.AllV fun x => f x x = some x) : union f s s = s := by
  apply Tree.ext (WF_union f ws ws) ws
  intro k
  rw [find?_union f ws ws]
  cases h : s.find? k with
  | none => rfl
  | some x => exact hf.find_some h

theorem inter_self {f : α → α → Option α} {s : Tree K α} (ws : WF s)
    (hf : s.AllV fun x => f x x = some x) : inter f s s = s := by
  apply Tree.ext (WF_inter f ws ws) ws
  intro k
  rw [find?_inter f ws ws]
  cases h : s.find? k with
  | none => rfl
  | some x => exact hf.find_some h

theorem diff_self {f : α → α → Option α} {s : Tree K α} (ws : WF s)
    (hf : s.AllV fun x => f x x = none) : diff f s s = .nil := by
  apply Tree.ext (WF_diff f ws ws) WF_nil
  intro k
  rw [find?_diff f ws ws]
  cases h : s.find? k with
  | none => rfl
  | some x => exact hf.find_some h

theorem leq_self {le : α → α → Bool} (kind : DefaultKind) :
    ∀ {s : Tree K α}, (s.AllV fun x => le x x = true) → leq le kind s s = true
  | .nil, _ => by simp [leq]
  | .leaf _ v, hle => by simpa [leq, AllV] using hle
  | .br _ _ _ _, ⟨hl, hr⟩ => by simp [leq, leq_self kind hl, leq_self kind hr]

theorem equal_self {eq : α → α → Bool} :
    ∀ {s : Tree K α}, (s.AllV fun x => eq x x = true) → equal eq s s = true
  | .nil, _ => rfl
  | .leaf _ v, heq => by simpa [equal, AllV] using heq
  | .br _ _ _ _, ⟨hl, hr⟩ => by simp [equal, equal_self hl, equal_self hr]

/-! ## The shortcuts change no result -/

section Shortcuts

variable {same : Tree K α → Tree K α → Bool} {veq : α → α → Bool}

omit [PatriciaKey K] in
/-- A shortcut that returns the old tree when the rebuilt children are the
old ones changes nothing, as long as the old tree is what the rebuilding
would build. -/
private theorem keepIf_eq {unchanged : Bool} {original rebuilt : Tree K α}
    (h : unchanged = true → original = rebuilt) : keepIf unchanged original rebuilt = rebuilt := by
  unfold keepIf
  split
  · next hu => exact h hu
  · rfl

/-! The uses of `keepIf_eq`: the rebuilding makes a well-formed branch from
its children, both of them new or one. -/

private theorem keepIf_both (hs : EqTestSound same) {p m : K} {l r l0 r0 : Tree K α}
    (w : WF (.br p m l0 r0)) :
    keepIf (same l l0 && same r r0) (.br p m l0 r0) (mkBr p m l r) = mkBr p m l r :=
  keepIf_eq fun h => by
    simp only [Bool.and_eq_true] at h
    rw [hs _ _ h.1, hs _ _ h.2, mkBr_of_ne_nil w.left_ne_nil w.right_ne_nil]

private theorem keepIf_left (hs : EqTestSound same) {p m : K} {l l0 r : Tree K α}
    (w : WF (.br p m l0 r)) :
    keepIf (same l l0) (.br p m l0 r) (mkBr p m l r) = mkBr p m l r :=
  keepIf_eq fun h => by rw [hs _ _ h, mkBr_of_ne_nil w.left_ne_nil w.right_ne_nil]

private theorem keepIf_right (hs : EqTestSound same) {p m : K} {l r r0 : Tree K α}
    (w : WF (.br p m l r0)) :
    keepIf (same r r0) (.br p m l r0) (mkBr p m l r) = mkBr p m l r :=
  keepIf_eq fun h => by rw [hs _ _ h, mkBr_of_ne_nil w.left_ne_nil w.right_ne_nil]

omit [PatriciaKey K] in
private theorem updateLeaf_eq (hv : EqTestSound veq) (k : K) (old : α) (o : Option α) :
    updateLeaf veq (.leaf k old) o = ofOpt k o := by
  cases o with
  | none => rfl
  | some c =>
    simp only [updateLeaf, ofOpt]
    split
    · next h => rw [hv c old h]
    · rfl

private theorem leafAt_eq (k : K) : ∀ t : Tree K α, leafAt k t = ofOpt k (t.find? k)
  | .nil => rfl
  | .leaf k' v => by
    simp only [leafAt, find?]
    split
    · next h => subst h; rfl
    · rfl
  | .br _ m l r => by
    simp only [leafAt, find?]
    split
    · exact leafAt_eq k l
    · exact leafAt_eq k r

private theorem interLeafRight_eq (hv : EqTestSound veq) (f : α → α → Option α)
    (s : Tree K α) (k : K) (b : α) :
    interLeafRight veq f s k b = ofOpt k (interOpt f (s.find? k) (some b)) := by
  unfold interLeafRight
  rw [leafAt_eq]
  cases s.find? k with
  | none => rfl
  | some a => exact updateLeaf_eq hv k a (f a b)

private theorem diffLeafLeft_eq (hv : EqTestSound veq) (f : α → α → Option α) (k : K)
    (a : α) (t : Tree K α) :
    diffLeafLeft veq f (.leaf k a) k a t = ofOpt k (diffOpt f (some a) (t.find? k)) := by
  unfold diffLeafLeft
  cases t.find? k with
  | none => rfl
  | some b => exact updateLeaf_eq hv k a (f a b)

/-- **Unchanged write.** Sparta's `update_leaf_by_key`, which keeps an
unchanged leaf and the branches above it, is `alter`. -/
theorem alterS_eq (hs : EqTestSound same) (hv : EqTestSound veq) (g : Option α → Option α)
    (k : K) : ∀ {t : Tree K α}, WF t → alterS same veq g k t = alter g k t
  | .nil, _ => rfl
  | .leaf k' v, _ => by
    simp only [alterS, alter]
    split
    · next he => subst he; exact updateLeaf_eq hv k v _
    · rfl
  | .br p m l r, w => by
    simp only [alterS, alter]
    split
    · split
      · rw [alterS_eq hs hv g k w.left]
        exact keepIf_left hs w
      · rw [alterS_eq hs hv g k w.right]
        exact keepIf_right hs w
    · rfl

/- Each of the four proofs below is a functional induction on the shortcut
operation, and only its first case has any content: when `same s t` holds,
the trees are equal, and the matching `*_self` lemma says the plain operation
already returns what the shortcut returns. In every other case the test is
false (`hsame`), so the two definitions take the same branch: the induction
hypotheses rewrite the recursive calls, with the well-formedness and the law
of the children taken from the hypotheses, and `keepIf_both`,
`keepIf_left`, `keepIf_right`, `alterS_eq`, `updateLeaf_eq`,
`interLeafRight_eq` or `diffLeafLeft_eq` erases the shortcut that case still
carries. The lemma list given to `grind` is that bookkeeping; no case needs a
fact about the bits of keys. -/

/-- **Union shortcut.** With `f x x = x` for every value the left tree
stores, Sparta's union with its shortcuts is the union. -/
theorem unionS_eq (hs : EqTestSound same) (hv : EqTestSound veq) {f : α → α → Option α}
    {s t : Tree K α} (ws : WF s) (wt : WF t) (hf : s.AllV fun x => f x x = some x) :
    unionS same veq f s t = union f s t := by
  induction s, t using unionS.induct same veq f with
  | case1 s t hsame =>
    -- `same s t = true`
    rw [unionS.eq_def]
    simp only [hsame, ite_true]
    obtain rfl := hs s t hsame
    exact (union_self ws hf).symm
  | _ =>
    -- `same s t = false`: both definitions take the same branch
    rw [unionS.eq_def]
    grind only [union, alterS_eq hs hv, keepIf_both hs, keepIf_left hs, keepIf_right hs,
      WF, AllV]

/-- **Intersection shortcut.** With `f x x = x` for every value the left
tree stores, Sparta's intersection with its shortcuts is the intersection. -/
theorem interS_eq (hs : EqTestSound same) (hv : EqTestSound veq) {f : α → α → Option α}
    {s t : Tree K α} (ws : WF s) (hf : s.AllV fun x => f x x = some x) :
    interS same veq f s t = inter f s t := by
  induction s, t using interS.induct same veq f with
  | case1 s t hsame =>
    -- `same s t = true`
    rw [interS.eq_def]
    simp only [hsame, ite_true]
    obtain rfl := hs s t hsame
    exact (inter_self ws hf).symm
  | _ =>
    -- `same s t = false`: both definitions take the same branch
    rw [interS.eq_def]
    grind only [inter, updateLeaf_eq hv, interLeafRight_eq hv, keepIf_both hs, WF, AllV]

/-- **Difference shortcut.** With `f x x` the default (`none`) for every
value the left tree stores, Sparta's difference with its shortcuts is the
difference. -/
theorem diffS_eq (hs : EqTestSound same) (hv : EqTestSound veq) {f : α → α → Option α}
    {s t : Tree K α} (ws : WF s) (hf : s.AllV fun x => f x x = none) :
    diffS same veq f s t = diff f s t := by
  induction s, t using diffS.induct same veq f with
  | case1 s t hsame =>
    -- `same s t = true`
    rw [diffS.eq_def]
    simp only [hsame, ite_true]
    obtain rfl := hs s t hsame
    exact (diff_self ws hf).symm
  | _ =>
    -- `same s t = false`: both definitions take the same branch
    rw [diffS.eq_def]
    grind only [diff, alterS_eq hs hv, diffLeafLeft_eq hv, keepIf_both hs, keepIf_left hs,
      keepIf_right hs, WF, AllV]

/-- **`leq` shortcut.** With `le x x` for every value the left tree stores,
Sparta's `leq` with its shortcut is `leq`. -/
theorem leqS_eq (hs : EqTestSound same) {le : α → α → Bool} (kind : DefaultKind)
    {s t : Tree K α} (hle : s.AllV fun x => le x x = true) :
    leqS same le kind s t = leq le kind s t := by
  induction s, t using leqS.induct same kind with
  | case1 s t hsame =>
    -- `same s t = true`
    rw [leqS.eq_def]
    simp only [hsame, ite_true]
    obtain rfl := hs s t hsame
    exact (leq_self kind hle).symm
  | _ =>
    -- `same s t = false`: both definitions take the same branch
    rw [leqS.eq_def]
    grind only [leq, AllV]

/-- **`is_subset_of` shortcut.** Computed as a `leq`, with Sparta's shortcut,
it is `subset`. -/
theorem subsetS_eq (hs : EqTestSound same) {s t : Tree K α} :
    leqS same (fun _ _ => true) .bottom s t = subset s t :=
  leqS_eq hs .bottom (AllV.imp (fun _ _ => rfl) (AllV_true s))

/-- **Equality shortcut.** With `eq x x` for every value the left tree
stores, Sparta's equality with its shortcut is `equal eq`. -/
theorem equalS_eq (hs : EqTestSound same) {eq : α → α → Bool} {s t : Tree K α}
    (heq : s.AllV fun x => eq x x = true) : equalS same eq s t = equal eq s t := by
  induction s, t using equalS.induct same with
  | case1 s t hsame =>
    -- `same s t = true`
    rw [equalS.eq_def]
    simp only [hsame, ite_true]
    obtain rfl := hs s t hsame
    exact (equal_self heq).symm
  | _ =>
    -- `same s t = false`: both definitions take the same branch
    rw [equalS.eq_def]
    grind only [equal, AllV]

/-- **Transform shortcut.** Sparta's `update_all_leafs`, which keeps
unchanged leaves and branches, is `transform`. -/
theorem transformS_eq (hs : EqTestSound same) (hv : EqTestSound veq) (g : α → Option α) :
    ∀ {t : Tree K α}, WF t → transformS same veq g t = transform g t
  | .nil, _ => rfl
  | .leaf k v, _ => updateLeaf_eq hv k v (g v)
  | .br p m l r, w => by
    simp only [transformS, transform, transformS_eq hs hv g w.left,
      transformS_eq hs hv g w.right]
    exact keepIf_both hs w

end Shortcuts

/-! ## The compiled operations

Each operation below is, logically, the plain operation of
`LeanSparta.Tree`, and compiles to the shortcut version (`*S`) that
compares tree addresses (`@[implemented_by]`). The theorems above say the
two agree for every sound pointer comparison (`EqTestSound`), given the hypotheses each operation takes
as proof arguments: well-formed trees and the conditions on the combining
function. The compiled address comparison is sound when equal
addresses mean equal trees, as for Lean's own `withPtrEq`; that is the
one fact about compiled code the proofs rely on. It needs keys and values
whose runtime form keeps all their information: Lean erases types and
propositions at runtime, so for a type that carries them as data, two
logically different values can be one object. Erased proofs cannot cause
this, since any two proofs of one proposition are equal. So each operation
also requires `RuntimeFaithful` keys and values, which only the types
`Faithful` lists have.

No safe definition exposes the address comparison: it exists only inside
the private `unsafe` implementations. -/

/-- The types whose values, when they differ logically, are different
objects at runtime: they carry no types or propositions as data, which Lean
erases. The list is closed: each constructor is the assumption about Lean's
compiler for one type, not a proof. -/
inductive Faithful : Type → Prop
  | uint8 : Faithful UInt8
  | uint16 : Faithful UInt16
  | uint32 : Faithful UInt32
  | uint64 : Faithful UInt64
  | nat : Faithful Nat
  | bool : Faithful Bool
  | unit : Faithful Unit

/-- A key or value type the compiled operations accept: one that `Faithful`
lists. -/
class RuntimeFaithful (β : Type) : Prop where
  faithful : Faithful β

instance : RuntimeFaithful UInt8 := ⟨.uint8⟩
instance : RuntimeFaithful UInt16 := ⟨.uint16⟩
instance : RuntimeFaithful UInt32 := ⟨.uint32⟩
instance : RuntimeFaithful UInt64 := ⟨.uint64⟩
instance : RuntimeFaithful Nat := ⟨.nat⟩
instance : RuntimeFaithful Bool := ⟨.bool⟩
instance : RuntimeFaithful Unit := ⟨.unit⟩

section Compiled

/- Each definition below names the `RuntimeFaithful` instances itself: a
definition takes an instance variable only if its body uses it, and these
bodies do not. The `variable` line provides them to the theorems. -/
variable [RuntimeFaithful K] [RuntimeFaithful α] {veq : α → α → Bool} {P : α → Prop}

private unsafe def alterImpl [RuntimeFaithful K] [RuntimeFaithful α]
    (veq : α → α → Bool) (g : Option α → Option α) (k : K)
    (t : Tree K α) (_w : WF t) (_hv : EqTestSound veq) : Tree K α :=
  alterS ptrEq veq g k t

/-- `alter`, compiled with Sparta's shortcuts. -/
@[implemented_by alterImpl]
def alterP [RuntimeFaithful K] [RuntimeFaithful α]
    (veq : α → α → Bool) (g : Option α → Option α) (k : K) (t : Tree K α)
    (_w : WF t) (_hv : EqTestSound veq) : Tree K α :=
  alter g k t

private unsafe def unionImpl [RuntimeFaithful K] [RuntimeFaithful α]
    (veq : α → α → Bool) (f : α → α → Option α) (s t : Tree K α)
    (_ws : WF s) (_wt : WF t) (_hP : AllV P s) (_hf : ∀ x, P x → f x x = some x)
    (_hv : EqTestSound veq) : Tree K α :=
  unionS ptrEq veq f s t

/-- `union`, compiled with Sparta's shortcuts, for a combining function that
keeps every stored value combined with itself. -/
@[implemented_by unionImpl]
def unionP [RuntimeFaithful K] [RuntimeFaithful α]
    (veq : α → α → Bool) (f : α → α → Option α) (s t : Tree K α) (_ws : WF s)
    (_wt : WF t) (_hP : AllV P s) (_hf : ∀ x, P x → f x x = some x) (_hv : EqTestSound veq) :
    Tree K α :=
  union f s t

private unsafe def interImpl [RuntimeFaithful K] [RuntimeFaithful α]
    (veq : α → α → Bool) (f : α → α → Option α) (s t : Tree K α)
    (_ws : WF s) (_wt : WF t) (_hP : AllV P s) (_hf : ∀ x, P x → f x x = some x)
    (_hv : EqTestSound veq) : Tree K α :=
  interS ptrEq veq f s t

/-- `inter`, compiled with Sparta's shortcuts, for a combining function that
keeps every stored value combined with itself. -/
@[implemented_by interImpl]
def interP [RuntimeFaithful K] [RuntimeFaithful α]
    (veq : α → α → Bool) (f : α → α → Option α) (s t : Tree K α) (_ws : WF s)
    (_wt : WF t) (_hP : AllV P s) (_hf : ∀ x, P x → f x x = some x) (_hv : EqTestSound veq) :
    Tree K α :=
  inter f s t

private unsafe def diffImpl [RuntimeFaithful K] [RuntimeFaithful α]
    (veq : α → α → Bool) (f : α → α → Option α) (s t : Tree K α)
    (_ws : WF s) (_wt : WF t) (_hP : AllV P s) (_hf : ∀ x, P x → f x x = none)
    (_hv : EqTestSound veq) : Tree K α :=
  diffS ptrEq veq f s t

/-- `diff`, compiled with Sparta's shortcuts, for a combining function that
drops every stored value combined with itself. -/
@[implemented_by diffImpl]
def diffP [RuntimeFaithful K] [RuntimeFaithful α]
    (veq : α → α → Bool) (f : α → α → Option α) (s t : Tree K α) (_ws : WF s)
    (_wt : WF t) (_hP : AllV P s) (_hf : ∀ x, P x → f x x = none) (_hv : EqTestSound veq) :
    Tree K α :=
  diff f s t

private unsafe def leqImpl [RuntimeFaithful K] [RuntimeFaithful α]
    (le : α → α → Bool) (kind : DefaultKind) (s t : Tree K α) (_ws : WF s)
    (_wt : WF t) (_hP : AllV P s) (_hle : ∀ x, P x → le x x = true) : Bool :=
  leqS ptrEq le kind s t

/-- `leq`, compiled with Sparta's shortcut, for an order that is reflexive on
the stored values. -/
@[implemented_by leqImpl]
def leqP [RuntimeFaithful K] [RuntimeFaithful α]
    (le : α → α → Bool) (kind : DefaultKind) (s t : Tree K α) (_ws : WF s) (_wt : WF t)
    (_hP : AllV P s) (_hle : ∀ x, P x → le x x = true) : Bool :=
  leq le kind s t

private unsafe def equalImpl [RuntimeFaithful K] [RuntimeFaithful α]
    (eq : α → α → Bool) (s t : Tree K α) (_hP : AllV P s)
    (_heq : ∀ x, P x → eq x x = true) : Bool :=
  equalS ptrEq eq s t

/-- `equal`, compiled with Sparta's shortcut, for an equality that is
reflexive on the stored values. -/
@[implemented_by equalImpl]
def equalP [RuntimeFaithful K] [RuntimeFaithful α]
    (eq : α → α → Bool) (s t : Tree K α) (_hP : AllV P s)
    (_heq : ∀ x, P x → eq x x = true) : Bool :=
  equal eq s t

private unsafe def transformImpl [RuntimeFaithful K] [RuntimeFaithful α]
    (veq : α → α → Bool) (g : α → Option α) (t : Tree K α)
    (_w : WF t) (_hv : EqTestSound veq) : Tree K α :=
  transformS ptrEq veq g t

/-- `transform`, compiled with Sparta's shortcuts. -/
@[implemented_by transformImpl]
def transformP [RuntimeFaithful K] [RuntimeFaithful α]
    (veq : α → α → Bool) (g : α → Option α) (t : Tree K α) (_w : WF t)
    (_hv : EqTestSound veq) : Tree K α :=
  transform g t

/-! Each theorem below unfolds a compiled operation to its logical
definition, the plain operation; it says nothing about the code that
`@[implemented_by]` runs. The audit pins these statements, so that a logical
body cannot drift. -/

theorem alterP_eq {g : Option α → Option α} {k : K} {t : Tree K α} {w : WF t}
    {hv : EqTestSound veq} : alterP veq g k t w hv = alter g k t :=
  rfl

theorem unionP_eq {f : α → α → Option α} {s t : Tree K α} {ws : WF s} {wt : WF t}
    {hP : AllV P s} {hf : ∀ x, P x → f x x = some x} {hv : EqTestSound veq} :
    unionP veq f s t ws wt hP hf hv = union f s t :=
  rfl

theorem interP_eq {f : α → α → Option α} {s t : Tree K α} {ws : WF s} {wt : WF t}
    {hP : AllV P s} {hf : ∀ x, P x → f x x = some x} {hv : EqTestSound veq} :
    interP veq f s t ws wt hP hf hv = inter f s t :=
  rfl

theorem diffP_eq {f : α → α → Option α} {s t : Tree K α} {ws : WF s} {wt : WF t}
    {hP : AllV P s} {hf : ∀ x, P x → f x x = none} {hv : EqTestSound veq} :
    diffP veq f s t ws wt hP hf hv = diff f s t :=
  rfl

theorem leqP_eq {le : α → α → Bool} {kind : DefaultKind} {s t : Tree K α} {ws : WF s}
    {wt : WF t} {hP : AllV P s} {hle : ∀ x, P x → le x x = true} :
    leqP le kind s t ws wt hP hle = leq le kind s t :=
  rfl

theorem equalP_eq {eq : α → α → Bool} {s t : Tree K α} {hP : AllV P s}
    {heq : ∀ x, P x → eq x x = true} : equalP eq s t hP heq = equal eq s t :=
  rfl

theorem transformP_eq {g : α → Option α} {t : Tree K α} {w : WF t} {hv : EqTestSound veq} :
    transformP veq g t w hv = transform g t :=
  rfl

end Compiled

end LeanSparta.Tree
