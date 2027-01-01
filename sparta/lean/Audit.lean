/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta
import Lean

/-!
# Audit

Building this file checks these things, and fails when any changes:

1. the exact statement of each main theorem (`#guard_msgs` around `#check`),
   so a weakened statement cannot pass unnoticed;
2. the definitions those statements name without unfolding them (`WF`,
   `find?`, `EqTestSound`, the conditions on combining functions and the
   others), each named definition of the interval model, the key instances,
   and the key and value types the compiled operations accept
   (`RuntimeFaithful` and its closed list `Faithful`), so a changed
   definition cannot change what a pinned statement means unnoticed;
3. every declaration whose compiled code runs a different definition
   (`@[implemented_by]`), with that definition, which must be the shortcut
   operation (`*S`) applied to Lean's address comparison `ptrEq` and to the
   definition's own parameters, in order; the declaration and the definition
   must each require `RuntimeFaithful` for the key and the value type;
4. every declaration of every LeanSparta module, private ones and the ones
   Lean generates included: none is an axiom; each rests only on Lean's
   standard axioms `propext`, `Classical.choice` and `Quot.sound`, so no
   `sorry` (`sorryAx`) and no native-code axiom (`Lean.ofReduceBool`,
   `bv_decide`'s) is behind any of them; none is `opaque`, `@[extern]` or
   `@[csimp]`; and none is `unsafe` or `@[implemented_by]` unless
   `compiledCode` lists it;
5. that Lean's kernel accepts every declaration of every LeanSparta module
   when they are added again, so none was stored without its check (as
   `debug.skipKernelTC` allows), and that no LeanSparta module uses the
   module system;
6. that Lean's kernel rejects a corrupted proof: the proof of
   `find?_inter` offered for the statement of `find?_union`. The same check
   with `find?_union`'s own proof must pass, so the rejection comes from the
   proof, not from how the check is set up.

Running it (`buck2 test fbsource//xplat/sparta/lean:audit`) also checks that
every module of `:LeanSparta` is among the modules this file imports, so
that checks 4 and 5 see every declaration.
-/

open Lean Elab Command

/-! ## The statements of the main theorems -/

/--
info: @LeanSparta.Tree.find?_alter : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (g : Option α → Option α) (k : K)
  {t : LeanSparta.Tree K α},
  t.WF → ∀ (k' : K), (LeanSparta.Tree.alter g k t).find? k' = if k' = k then g (t.find? k) else t.find? k'
-/
#guard_msgs in
#check @LeanSparta.Tree.find?_alter

/--
info: @LeanSparta.Tree.WF_alter : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (g : Option α → Option α) (k : K)
  {t : LeanSparta.Tree K α}, t.WF → (LeanSparta.Tree.alter g k t).WF
-/
#guard_msgs in
#check @LeanSparta.Tree.WF_alter

/--
info: @LeanSparta.Tree.find?_union : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (f : α → α → Option α)
  {s t : LeanSparta.Tree K α},
  s.WF → t.WF → ∀ (k : K), (LeanSparta.Tree.union f s t).find? k = LeanSparta.Tree.unionOpt f (s.find? k) (t.find? k)
-/
#guard_msgs in
#check @LeanSparta.Tree.find?_union

/--
info: @LeanSparta.Tree.WF_union : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (f : α → α → Option α)
  {s t : LeanSparta.Tree K α}, s.WF → t.WF → (LeanSparta.Tree.union f s t).WF
-/
#guard_msgs in
#check @LeanSparta.Tree.WF_union

/--
info: @LeanSparta.Tree.find?_inter : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (f : α → α → Option α)
  {s t : LeanSparta.Tree K α},
  s.WF → t.WF → ∀ (k : K), (LeanSparta.Tree.inter f s t).find? k = LeanSparta.Tree.interOpt f (s.find? k) (t.find? k)
-/
#guard_msgs in
#check @LeanSparta.Tree.find?_inter

/--
info: @LeanSparta.Tree.WF_inter : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (f : α → α → Option α)
  {s t : LeanSparta.Tree K α}, s.WF → t.WF → (LeanSparta.Tree.inter f s t).WF
-/
#guard_msgs in
#check @LeanSparta.Tree.WF_inter

/--
info: @LeanSparta.Tree.find?_diff : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (f : α → α → Option α)
  {s t : LeanSparta.Tree K α},
  s.WF → t.WF → ∀ (k : K), (LeanSparta.Tree.diff f s t).find? k = LeanSparta.Tree.diffOpt f (s.find? k) (t.find? k)
-/
#guard_msgs in
#check @LeanSparta.Tree.find?_diff

/--
info: @LeanSparta.Tree.WF_diff : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (f : α → α → Option α)
  {s t : LeanSparta.Tree K α}, s.WF → t.WF → (LeanSparta.Tree.diff f s t).WF
-/
#guard_msgs in
#check @LeanSparta.Tree.WF_diff

/--
info: @LeanSparta.Tree.leq_spec : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (le : α → α → Bool)
  (kind : LeanSparta.Tree.DefaultKind) {s t : LeanSparta.Tree K α},
  s.WF →
    t.WF →
      (LeanSparta.Tree.leq le kind s t = true ↔
        ∀ (k : K), LeanSparta.Tree.leqOpt le kind (s.find? k) (t.find? k) = true)
-/
#guard_msgs in
#check @LeanSparta.Tree.leq_spec

/--
info: @LeanSparta.Tree.subset_spec : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {s t : LeanSparta.Tree K α},
  s.WF → t.WF → (s.subset t = true ↔ ∀ (k : K), s.contains k = true → t.contains k = true)
-/
#guard_msgs in
#check @LeanSparta.Tree.subset_spec

/--
info: @LeanSparta.Tree.ext : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {s t : LeanSparta.Tree K α},
  s.WF → t.WF → (∀ (k : K), s.find? k = t.find? k) → s = t
-/
#guard_msgs in
#check @LeanSparta.Tree.ext

/--
info: @LeanSparta.Tree.equal_spec : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (eq : α → α → Bool),
  (∀ (a b : α), eq a b = true ↔ a = b) →
    ∀ {s t : LeanSparta.Tree K α},
      s.WF → t.WF → (LeanSparta.Tree.equal eq s t = true ↔ ∀ (k : K), s.find? k = t.find? k)
-/
#guard_msgs in
#check @LeanSparta.Tree.equal_spec

/--
info: @LeanSparta.Tree.equal_iff_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (eq : α → α → Bool),
  (∀ (a b : α), eq a b = true ↔ a = b) → ∀ {s t : LeanSparta.Tree K α}, LeanSparta.Tree.equal eq s t = true ↔ s = t
-/
#guard_msgs in
#check @LeanSparta.Tree.equal_iff_eq

/--
info: @LeanSparta.Tree.find?_filter : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (pred : K → α → Bool)
  {t : LeanSparta.Tree K α},
  t.WF → ∀ (k : K), (LeanSparta.Tree.filter pred t).find? k = Option.filter (pred k) (t.find? k)
-/
#guard_msgs in
#check @LeanSparta.Tree.find?_filter

/--
info: @LeanSparta.Tree.find?_transform : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (g : α → Option α)
  {t : LeanSparta.Tree K α}, t.WF → ∀ (k : K), (LeanSparta.Tree.transform g t).find? k = (t.find? k).bind g
-/
#guard_msgs in
#check @LeanSparta.Tree.find?_transform

/--
info: @LeanSparta.Tree.find?_eraseMatching : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (keyMask : K)
  {t : LeanSparta.Tree K α},
  t.WF → ∀ (k : K), (LeanSparta.Tree.eraseMatching keyMask t).find? k = if keyMask &&& k = 0 then t.find? k else none
-/
#guard_msgs in
#check @LeanSparta.Tree.find?_eraseMatching

/--
info: @LeanSparta.Tree.WF_filter : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (pred : K → α → Bool)
  {t : LeanSparta.Tree K α}, t.WF → (LeanSparta.Tree.filter pred t).WF
-/
#guard_msgs in
#check @LeanSparta.Tree.WF_filter

/--
info: @LeanSparta.Tree.WF_transform : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (g : α → Option α)
  {t : LeanSparta.Tree K α}, t.WF → (LeanSparta.Tree.transform g t).WF
-/
#guard_msgs in
#check @LeanSparta.Tree.WF_transform

/--
info: @LeanSparta.Tree.WF_eraseMatching : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (keyMask : K)
  {t : LeanSparta.Tree K α}, t.WF → (LeanSparta.Tree.eraseMatching keyMask t).WF
-/
#guard_msgs in
#check @LeanSparta.Tree.WF_eraseMatching

/--
info: @LeanSparta.Tree.mem_toList : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {t : LeanSparta.Tree K α},
  t.WF → ∀ (k : K) (v : α), (k, v) ∈ t.toList ↔ t.find? k = some v
-/
#guard_msgs in
#check @LeanSparta.Tree.mem_toList

/--
info: @LeanSparta.Tree.toList_keys_distinct : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {t : LeanSparta.Tree K α},
  t.WF → (List.map Prod.fst t.toList).Nodup
-/
#guard_msgs in
#check @LeanSparta.Tree.toList_keys_distinct

/--
info: @LeanSparta.Tree.fold_eq_foldl : ∀ {K α β : Type} (f : β → K → α → β) (init : β) (t : LeanSparta.Tree K α),
  LeanSparta.Tree.fold f init t = List.foldl (fun acc kv => f acc kv.fst kv.snd) init t.toList
-/
#guard_msgs in
#check @LeanSparta.Tree.fold_eq_foldl

/--
info: @LeanSparta.Tree.size_eq_length_toList : ∀ {K α : Type} (t : LeanSparta.Tree K α), t.size = t.toList.length
-/
#guard_msgs in
#check @LeanSparta.Tree.size_eq_length_toList

/--
info: @LeanSparta.Tree.contains_iff : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {t : LeanSparta.Tree K α} {k : K},
  t.contains k = true ↔ ∃ v, t.find? k = some v
-/
#guard_msgs in
#check @LeanSparta.Tree.contains_iff

/--
info: @LeanSparta.Tree.alterS_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  {same : LeanSparta.Tree K α → LeanSparta.Tree K α → Bool} {veq : α → α → Bool},
  LeanSparta.Tree.EqTestSound same →
    LeanSparta.Tree.EqTestSound veq →
      ∀ (g : Option α → Option α) (k : K) {t : LeanSparta.Tree K α},
        t.WF → LeanSparta.Tree.alterS same veq g k t = LeanSparta.Tree.alter g k t
-/
#guard_msgs in
#check @LeanSparta.Tree.alterS_eq

/--
info: @LeanSparta.Tree.unionS_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  {same : LeanSparta.Tree K α → LeanSparta.Tree K α → Bool} {veq : α → α → Bool},
  LeanSparta.Tree.EqTestSound same →
    LeanSparta.Tree.EqTestSound veq →
      ∀ {f : α → α → Option α} {s t : LeanSparta.Tree K α},
        s.WF →
          t.WF →
            LeanSparta.Tree.AllV (fun x => f x x = some x) s →
              LeanSparta.Tree.unionS same veq f s t = LeanSparta.Tree.union f s t
-/
#guard_msgs in
#check @LeanSparta.Tree.unionS_eq

/--
info: @LeanSparta.Tree.interS_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  {same : LeanSparta.Tree K α → LeanSparta.Tree K α → Bool} {veq : α → α → Bool},
  LeanSparta.Tree.EqTestSound same →
    LeanSparta.Tree.EqTestSound veq →
      ∀ {f : α → α → Option α} {s t : LeanSparta.Tree K α},
        s.WF →
          LeanSparta.Tree.AllV (fun x => f x x = some x) s →
            LeanSparta.Tree.interS same veq f s t = LeanSparta.Tree.inter f s t
-/
#guard_msgs in
#check @LeanSparta.Tree.interS_eq

/--
info: @LeanSparta.Tree.diffS_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  {same : LeanSparta.Tree K α → LeanSparta.Tree K α → Bool} {veq : α → α → Bool},
  LeanSparta.Tree.EqTestSound same →
    LeanSparta.Tree.EqTestSound veq →
      ∀ {f : α → α → Option α} {s t : LeanSparta.Tree K α},
        s.WF →
          LeanSparta.Tree.AllV (fun x => f x x = none) s →
            LeanSparta.Tree.diffS same veq f s t = LeanSparta.Tree.diff f s t
-/
#guard_msgs in
#check @LeanSparta.Tree.diffS_eq

/--
info: @LeanSparta.Tree.leqS_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  {same : LeanSparta.Tree K α → LeanSparta.Tree K α → Bool},
  LeanSparta.Tree.EqTestSound same →
    ∀ {le : α → α → Bool} (kind : LeanSparta.Tree.DefaultKind) {s t : LeanSparta.Tree K α},
      LeanSparta.Tree.AllV (fun x => le x x = true) s →
        LeanSparta.Tree.leqS same le kind s t = LeanSparta.Tree.leq le kind s t
-/
#guard_msgs in
#check @LeanSparta.Tree.leqS_eq

/--
info: @LeanSparta.Tree.subsetS_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  {same : LeanSparta.Tree K α → LeanSparta.Tree K α → Bool},
  LeanSparta.Tree.EqTestSound same →
    ∀ {s t : LeanSparta.Tree K α},
      LeanSparta.Tree.leqS same (fun x x_1 => true) LeanSparta.Tree.DefaultKind.bottom s t = s.subset t
-/
#guard_msgs in
#check @LeanSparta.Tree.subsetS_eq

/--
info: @LeanSparta.Tree.equalS_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  {same : LeanSparta.Tree K α → LeanSparta.Tree K α → Bool},
  LeanSparta.Tree.EqTestSound same →
    ∀ {eq : α → α → Bool} {s t : LeanSparta.Tree K α},
      LeanSparta.Tree.AllV (fun x => eq x x = true) s →
        LeanSparta.Tree.equalS same eq s t = LeanSparta.Tree.equal eq s t
-/
#guard_msgs in
#check @LeanSparta.Tree.equalS_eq

/--
info: @LeanSparta.Tree.transformS_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  {same : LeanSparta.Tree K α → LeanSparta.Tree K α → Bool} {veq : α → α → Bool},
  LeanSparta.Tree.EqTestSound same →
    LeanSparta.Tree.EqTestSound veq →
      ∀ (g : α → Option α) {t : LeanSparta.Tree K α},
        t.WF → LeanSparta.Tree.transformS same veq g t = LeanSparta.Tree.transform g t
-/
#guard_msgs in
#check @LeanSparta.Tree.transformS_eq

/--
info: @LeanSparta.Tree.alterP_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] {veq : α → α → Bool}
  {g : Option α → Option α} {k : K} {t : LeanSparta.Tree K α} {w : t.WF} {hv : LeanSparta.Tree.EqTestSound veq},
  LeanSparta.Tree.alterP veq g k t w hv = LeanSparta.Tree.alter g k t
-/
#guard_msgs in
#check @LeanSparta.Tree.alterP_eq

/--
info: @LeanSparta.Tree.unionP_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] {veq : α → α → Bool}
  {P : α → Prop} {f : α → α → Option α} {s t : LeanSparta.Tree K α} {ws : s.WF} {wt : t.WF}
  {hP : LeanSparta.Tree.AllV P s} {hf : ∀ (x : α), P x → f x x = some x} {hv : LeanSparta.Tree.EqTestSound veq},
  LeanSparta.Tree.unionP veq f s t ws wt hP hf hv = LeanSparta.Tree.union f s t
-/
#guard_msgs in
#check @LeanSparta.Tree.unionP_eq

/--
info: @LeanSparta.Tree.interP_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] {veq : α → α → Bool}
  {P : α → Prop} {f : α → α → Option α} {s t : LeanSparta.Tree K α} {ws : s.WF} {wt : t.WF}
  {hP : LeanSparta.Tree.AllV P s} {hf : ∀ (x : α), P x → f x x = some x} {hv : LeanSparta.Tree.EqTestSound veq},
  LeanSparta.Tree.interP veq f s t ws wt hP hf hv = LeanSparta.Tree.inter f s t
-/
#guard_msgs in
#check @LeanSparta.Tree.interP_eq

/--
info: @LeanSparta.Tree.diffP_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] {veq : α → α → Bool}
  {P : α → Prop} {f : α → α → Option α} {s t : LeanSparta.Tree K α} {ws : s.WF} {wt : t.WF}
  {hP : LeanSparta.Tree.AllV P s} {hf : ∀ (x : α), P x → f x x = none} {hv : LeanSparta.Tree.EqTestSound veq},
  LeanSparta.Tree.diffP veq f s t ws wt hP hf hv = LeanSparta.Tree.diff f s t
-/
#guard_msgs in
#check @LeanSparta.Tree.diffP_eq

/--
info: @LeanSparta.Tree.leqP_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] [inst_1 : LeanSparta.Tree.RuntimeFaithful K]
  [inst_2 : LeanSparta.Tree.RuntimeFaithful α] {P : α → Prop} {le : α → α → Bool} {kind : LeanSparta.Tree.DefaultKind}
  {s t : LeanSparta.Tree K α} {ws : s.WF} {wt : t.WF} {hP : LeanSparta.Tree.AllV P s}
  {hle : ∀ (x : α), P x → le x x = true},
  LeanSparta.Tree.leqP le kind s t ws wt hP hle = LeanSparta.Tree.leq le kind s t
-/
#guard_msgs in
#check @LeanSparta.Tree.leqP_eq

/--
info: @LeanSparta.Tree.equalP_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] {P : α → Prop}
  {eq : α → α → Bool} {s t : LeanSparta.Tree K α} {hP : LeanSparta.Tree.AllV P s}
  {heq : ∀ (x : α), P x → eq x x = true}, LeanSparta.Tree.equalP eq s t hP heq = LeanSparta.Tree.equal eq s t
-/
#guard_msgs in
#check @LeanSparta.Tree.equalP_eq

/--
info: @LeanSparta.Tree.transformP_eq : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] {veq : α → α → Bool}
  {g : α → Option α} {t : LeanSparta.Tree K α} {w : t.WF} {hv : LeanSparta.Tree.EqTestSound veq},
  LeanSparta.Tree.transformP veq g t w hv = LeanSparta.Tree.transform g t
-/
#guard_msgs in
#check @LeanSparta.Tree.transformP_eq

/--
info: @LeanSparta.Map.get_update : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] [inst_3 : BEq α]
  [inst_4 : LawfulBEq α] {d : α} (g : α → α) (k : K) (m : LeanSparta.Map K α d) (k' : K),
  (LeanSparta.Map.update g k m).get k' = if k' = k then g (m.get k) else m.get k'
-/
#guard_msgs in
#check @LeanSparta.Map.get_update

/--
info: @LeanSparta.Map.get_unionWith : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] [inst_3 : BEq α]
  [inst_4 : LawfulBEq α] {d : α} {f : α → α → α} (hf : LeanSparta.Idempotent f) (hid : LeanSparta.DefaultIsIdentity d f)
  (m n : LeanSparta.Map K α d) (k : K), (LeanSparta.Map.unionWith f hf hid m n).get k = f (m.get k) (n.get k)
-/
#guard_msgs in
#check @LeanSparta.Map.get_unionWith

/--
info: @LeanSparta.Map.get_intersectionWith : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] [inst_3 : BEq α]
  [inst_4 : LawfulBEq α] {d : α} {f : α → α → α} (hf : LeanSparta.Idempotent f) (m n : LeanSparta.Map K α d) (k : K),
  (LeanSparta.Map.intersectionWith f hf m n).get k =
    match m.find? k, n.find? k with
    | some a, some b => f a b
    | x, x_1 => d
-/
#guard_msgs in
#check @LeanSparta.Map.get_intersectionWith

/--
info: @LeanSparta.Map.get_differenceWith : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] [inst_3 : BEq α]
  [inst_4 : LawfulBEq α] {d : α} {f : α → α → α} (hf : LeanSparta.SelfDiffIsDefault d f)
  (habs : LeanSparta.DefaultAbsorbs d f) (m n : LeanSparta.Map K α d) (k : K),
  (LeanSparta.Map.differenceWith f hf habs m n).get k =
    match m.find? k, n.find? k with
    | some a, none => a
    | some a, some b => f a b
    | none, x => d
-/
#guard_msgs in
#check @LeanSparta.Map.get_differenceWith

/--
info: @LeanSparta.Map.leq_iff : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] [inst_1 : LeanSparta.Tree.RuntimeFaithful K]
  [inst_2 : LeanSparta.Tree.RuntimeFaithful α] {d : α} (le : α → α → Bool) (hle : ∀ (x : α), le x x = true)
  (kind : LeanSparta.Tree.DefaultKind) (m n : LeanSparta.Map K α d),
  LeanSparta.Map.leq le hle kind m n = true ↔ ∀ (k : K), LeanSparta.Tree.leqOpt le kind (m.find? k) (n.find? k) = true
-/
#guard_msgs in
#check @LeanSparta.Map.leq_iff

/--
info: @LeanSparta.Map.leq_iff_get : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] {d : α} (le : α → α → Bool)
  (hle : ∀ (x : α), le x x = true) (kind : LeanSparta.Tree.DefaultKind),
  (∀ (x : α),
      x ≠ d →
        le x d = (kind == LeanSparta.Tree.DefaultKind.top) ∧ le d x = (kind == LeanSparta.Tree.DefaultKind.bottom)) →
    ∀ (m n : LeanSparta.Map K α d), LeanSparta.Map.leq le hle kind m n = true ↔ ∀ (k : K), le (m.get k) (n.get k) = true
-/
#guard_msgs in
#check @LeanSparta.Map.leq_iff_get

/--
info: @LeanSparta.Map.equals_iff : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] [inst_3 : BEq α]
  [inst_4 : LawfulBEq α] {d : α} (m n : LeanSparta.Map K α d), m.equals n = true ↔ ∀ (k : K), m.get k = n.get k
-/
#guard_msgs in
#check @LeanSparta.Map.equals_iff

/--
info: @LeanSparta.Map.ext : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α} {m n : LeanSparta.Map K α d},
  (∀ (k : K), m.get k = n.get k) → m = n
-/
#guard_msgs in
#check @LeanSparta.Map.ext

/--
info: @LeanSparta.Map.get_transform : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] [inst_3 : BEq α]
  [inst_4 : LawfulBEq α] {d : α} (g : α → α) (m : LeanSparta.Map K α d) (k : K),
  (LeanSparta.Map.transform g m).get k =
    match m.find? k with
    | some v => g v
    | none => d
-/
#guard_msgs in
#check @LeanSparta.Map.get_transform

/--
info: @LeanSparta.Map.find?_filter : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α} (pred : K → α → Bool)
  (m : LeanSparta.Map K α d) (k : K), (LeanSparta.Map.filter pred m).find? k = Option.filter (pred k) (m.find? k)
-/
#guard_msgs in
#check @LeanSparta.Map.find?_filter

/--
info: @LeanSparta.Map.find?_eraseAllMatching : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α} (keyMask : K)
  (m : LeanSparta.Map K α d) (k : K),
  (LeanSparta.Map.eraseAllMatching keyMask m).find? k = if keyMask &&& k = 0 then m.find? k else none
-/
#guard_msgs in
#check @LeanSparta.Map.find?_eraseAllMatching

/--
info: @LeanSparta.Map.mem_toList : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α} (m : LeanSparta.Map K α d) (k : K)
  (v : α), (k, v) ∈ m.toList ↔ m.find? k = some v
-/
#guard_msgs in
#check @LeanSparta.Map.mem_toList

/--
info: @LeanSparta.Map.toList_keys_distinct : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α}
  (m : LeanSparta.Map K α d), (List.map Prod.fst m.toList).Nodup
-/
#guard_msgs in
#check @LeanSparta.Map.toList_keys_distinct

/--
info: @LeanSparta.Map.size_eq_length_toList : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α}
  (m : LeanSparta.Map K α d), m.size = m.toList.length
-/
#guard_msgs in
#check @LeanSparta.Map.size_eq_length_toList

/--
info: @LeanSparta.Map.fold_eq_foldl : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α} {β : Type} (f : β → K → α → β)
  (init : β) (m : LeanSparta.Map K α d),
  LeanSparta.Map.fold f init m = List.foldl (fun acc kv => f acc kv.fst kv.snd) init m.toList
-/
#guard_msgs in
#check @LeanSparta.Map.fold_eq_foldl

/--
info: @LeanSparta.Map.get_insertOrAssign : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] [inst_3 : BEq α]
  [inst_4 : LawfulBEq α] {d : α} (k : K) (v : α) (m : LeanSparta.Map K α d) (k' : K),
  (LeanSparta.Map.insertOrAssign k v m).get k' = if k' = k then v else m.get k'
-/
#guard_msgs in
#check @LeanSparta.Map.get_insertOrAssign

/--
info: @LeanSparta.Map.get_remove : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] [inst_2 : LeanSparta.Tree.RuntimeFaithful α] [inst_3 : BEq α]
  [inst_4 : LawfulBEq α] {d : α} (k : K) (m : LeanSparta.Map K α d) (k' : K),
  (LeanSparta.Map.remove k m).get k' = if k' = k then d else m.get k'
-/
#guard_msgs in
#check @LeanSparta.Map.get_remove

/--
info: @LeanSparta.Map.find?_eq_none_iff : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α} {m : LeanSparta.Map K α d}
  {k : K}, m.find? k = none ↔ m.get k = d
-/
#guard_msgs in
#check @LeanSparta.Map.find?_eq_none_iff

/--
info: @LeanSparta.Map.get_empty : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α} (k : K),
  LeanSparta.Map.empty.get k = d
-/
#guard_msgs in
#check @LeanSparta.Map.get_empty

/--
info: @LeanSparta.Map.isEmpty_iff : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α} {m : LeanSparta.Map K α d},
  m.isEmpty = true ↔ ∀ (k : K), m.get k = d
-/
#guard_msgs in
#check @LeanSparta.Map.isEmpty_iff

/--
info: @LeanSparta.Map.get_filter : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α} (pred : K → α → Bool)
  (m : LeanSparta.Map K α d) (k : K),
  (LeanSparta.Map.filter pred m).get k = if pred k (m.get k) = true then m.get k else d
-/
#guard_msgs in
#check @LeanSparta.Map.get_filter

/--
info: @LeanSparta.Map.get_eraseAllMatching : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] {d : α} (keyMask : K)
  (m : LeanSparta.Map K α d) (k : K),
  (LeanSparta.Map.eraseAllMatching keyMask m).get k = if keyMask &&& k = 0 then m.get k else d
-/
#guard_msgs in
#check @LeanSparta.Map.get_eraseAllMatching

/--
info: @LeanSparta.Set.contains_insert : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] (k : K) (s : LeanSparta.Set K) (k' : K),
  (LeanSparta.Set.insert k s).contains k' = (k' == k || s.contains k')
-/
#guard_msgs in
#check @LeanSparta.Set.contains_insert

/--
info: @LeanSparta.Set.contains_remove : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] (k : K) (s : LeanSparta.Set K) (k' : K),
  (LeanSparta.Set.remove k s).contains k' = (k' != k && s.contains k')
-/
#guard_msgs in
#check @LeanSparta.Set.contains_remove

/--
info: @LeanSparta.Set.contains_union : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] (s t : LeanSparta.Set K) (k : K),
  (s.union t).contains k = (s.contains k || t.contains k)
-/
#guard_msgs in
#check @LeanSparta.Set.contains_union

/--
info: @LeanSparta.Set.contains_inter : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] (s t : LeanSparta.Set K) (k : K),
  (s.inter t).contains k = (s.contains k && t.contains k)
-/
#guard_msgs in
#check @LeanSparta.Set.contains_inter

/--
info: @LeanSparta.Set.contains_diff : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] (s t : LeanSparta.Set K) (k : K),
  (s.diff t).contains k = (s.contains k && !t.contains k)
-/
#guard_msgs in
#check @LeanSparta.Set.contains_diff

/--
info: @LeanSparta.Set.isSubsetOf_iff : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K]
  [inst_1 : LeanSparta.Tree.RuntimeFaithful K] (s t : LeanSparta.Set K),
  s.isSubsetOf t = true ↔ ∀ (k : K), s.contains k = true → t.contains k = true
-/
#guard_msgs in
#check @LeanSparta.Set.isSubsetOf_iff

/--
info: @LeanSparta.Set.equals_iff : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] [inst_1 : LeanSparta.Tree.RuntimeFaithful K]
  (s t : LeanSparta.Set K), s.equals t = true ↔ ∀ (k : K), s.contains k = t.contains k
-/
#guard_msgs in
#check @LeanSparta.Set.equals_iff

/--
info: @LeanSparta.Set.ext : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] {s t : LeanSparta.Set K},
  (∀ (k : K), s.contains k = t.contains k) → s = t
-/
#guard_msgs in
#check @LeanSparta.Set.ext

/--
info: @LeanSparta.Set.contains_filter : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] (pred : K → Bool)
  (s : LeanSparta.Set K) (k : K), (LeanSparta.Set.filter pred s).contains k = (s.contains k && pred k)
-/
#guard_msgs in
#check @LeanSparta.Set.contains_filter

/--
info: @LeanSparta.Set.contains_eraseAllMatching : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] (keyMask : K)
  (s : LeanSparta.Set K) (k : K),
  (LeanSparta.Set.eraseAllMatching keyMask s).contains k = (decide (keyMask &&& k = 0) && s.contains k)
-/
#guard_msgs in
#check @LeanSparta.Set.contains_eraseAllMatching

/--
info: @LeanSparta.Set.mem_toList : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] (s : LeanSparta.Set K) (k : K),
  k ∈ s.toList ↔ s.contains k = true
-/
#guard_msgs in
#check @LeanSparta.Set.mem_toList

/--
info: @LeanSparta.Set.hash_eq_of_contains_eq : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] (keyHash : K → UInt64)
  (combine : UInt64 → UInt64 → UInt64) {s t : LeanSparta.Set K},
  (∀ (k : K), s.contains k = t.contains k) →
    LeanSparta.Set.hash keyHash combine s = LeanSparta.Set.hash keyHash combine t
-/
#guard_msgs in
#check @LeanSparta.Set.hash_eq_of_contains_eq

/--
info: @LeanSparta.Set.toList_nodup : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] (s : LeanSparta.Set K), s.toList.Nodup
-/
#guard_msgs in
#check @LeanSparta.Set.toList_nodup

/--
info: @LeanSparta.Set.size_eq_length_toList : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] (s : LeanSparta.Set K),
  s.size = s.toList.length
-/
#guard_msgs in
#check @LeanSparta.Set.size_eq_length_toList

/--
info: @LeanSparta.Set.fold_eq_foldl : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] {β : Type} (f : β → K → β) (init : β)
  (s : LeanSparta.Set K), LeanSparta.Set.fold f init s = List.foldl f init s.toList
-/
#guard_msgs in
#check @LeanSparta.Set.fold_eq_foldl

/--
info: @LeanSparta.Set.singleton?_eq_some_iff : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] {s : LeanSparta.Set K} {k : K},
  s.singleton? = some k ↔ s.toList = [k]
-/
#guard_msgs in
#check @LeanSparta.Set.singleton?_eq_some_iff

/--
info: @LeanSparta.Set.contains_empty : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] (k : K),
  LeanSparta.Set.empty.contains k = false
-/
#guard_msgs in
#check @LeanSparta.Set.contains_empty

/--
info: @LeanSparta.Set.isEmpty_iff : ∀ {K : Type} [inst : LeanSparta.PatriciaKey K] {s : LeanSparta.Set K},
  s.isEmpty = true ↔ ∀ (k : K), s.contains k = false
-/
#guard_msgs in
#check @LeanSparta.Set.isEmpty_iff

/-! Sparta's `IntervalDomain` (`LeanSparta/Interval`): addition, what the
constructors describe, the order, and the best interval for a set. -/

/--
info: @LeanSparta.Interval.toInt_intMax_sub_of_pos : ∀ {n : Nat} {a : BitVec n},
  0 < a.toInt → (BitVec.intMax n - a).toInt = (BitVec.intMax n).toInt - a.toInt
-/
#guard_msgs in
#check @LeanSparta.Interval.toInt_intMax_sub_of_pos

/--
info: @LeanSparta.Interval.toInt_intMin_sub_of_neg : ∀ {n : Nat} [NeZero n] {a : BitVec n},
  a.toInt < 0 → (BitVec.intMin n - a).toInt = (BitVec.intMin n).toInt - a.toInt
-/
#guard_msgs in
#check @LeanSparta.Interval.toInt_intMin_sub_of_neg

/--
info: @LeanSparta.Interval.toInt_add_of_not_clamped : ∀ {n : Nat} [NeZero n] {a b : BitVec n},
  ¬(0 < a.toInt ∧ (BitVec.intMax n - a).toInt < b.toInt) →
    ¬(a.toInt < 0 ∧ b.toInt < (BitVec.intMin n - a).toInt) → (a + b).toInt = a.toInt + b.toInt
-/
#guard_msgs in
#check @LeanSparta.Interval.toInt_add_of_not_clamped

/--
info: @LeanSparta.Interval.clampedAdd_toInt : ∀ {n : Nat} [NeZero n] (a b : BitVec n),
  (LeanSparta.Interval.clampedAdd a b).toInt =
    max (BitVec.intMin n).toInt (min (BitVec.intMax n).toInt (a.toInt + b.toInt))
-/
#guard_msgs in
#check @LeanSparta.Interval.clampedAdd_toInt

/--
info: @LeanSparta.Interval.clampedAdd_comm : ∀ {n : Nat} [NeZero n] (a b : BitVec n),
  LeanSparta.Interval.clampedAdd a b = LeanSparta.Interval.clampedAdd b a
-/
#guard_msgs in
#check @LeanSparta.Interval.clampedAdd_comm

/--
info: @LeanSparta.Interval.add_sound : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n) {x y : Int},
  a.gamma x → b.gamma y → (a.add b).gamma (x + y)
-/
#guard_msgs in
#check @LeanSparta.Interval.add_sound

/--
info: @LeanSparta.Interval.addNum_sound : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n) (k : BitVec n) {x : Int},
  a.gamma x → (a.addNum k).gamma (x + k.toInt)
-/
#guard_msgs in
#check @LeanSparta.Interval.addNum_sound

/--
info: @LeanSparta.Interval.add_comm : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n), a.add b = b.add a
-/
#guard_msgs in
#check @LeanSparta.Interval.add_comm

/--
info: @LeanSparta.Interval.add_bottom_left : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  LeanSparta.Interval.bottom.add a = LeanSparta.Interval.bottom
-/
#guard_msgs in
#check @LeanSparta.Interval.add_bottom_left

/--
info: @LeanSparta.Interval.add_bottom_right : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a.add LeanSparta.Interval.bottom = LeanSparta.Interval.bottom
-/
#guard_msgs in
#check @LeanSparta.Interval.add_bottom_right

/--
info: @LeanSparta.Interval.isBottom_add : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  (a.add b).isBottom = (a.isBottom || b.isBottom)
-/
#guard_msgs in
#check @LeanSparta.Interval.isBottom_add

/--
info: @LeanSparta.Interval.isBottom_addNum : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n) (k : BitVec n),
  (a.addNum k).isBottom = a.isBottom
-/
#guard_msgs in
#check @LeanSparta.Interval.isBottom_addNum

/--
info: @LeanSparta.Interval.addNum_bottom : ∀ {n : Nat} [inst : NeZero n] (k : BitVec n),
  LeanSparta.Interval.bottom.addNum k = LeanSparta.Interval.bottom
-/
#guard_msgs in
#check @LeanSparta.Interval.addNum_bottom

/--
info: @LeanSparta.Interval.add_least : ∀ {n : Nat} [inst : NeZero n] (a b c : LeanSparta.Interval n),
  (∀ (x y : Int), a.gamma x → b.gamma y → c.gamma (x + y)) → (a.add b).leq c = true
-/
#guard_msgs in
#check @LeanSparta.Interval.add_least

/--
info: @LeanSparta.Interval.add_leq_add : ∀ {n : Nat} [inst : NeZero n] {a b c d : LeanSparta.Interval n},
  a.leq c = true → b.leq d = true → (a.add b).leq (c.add d) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.add_leq_add

/--
info: @LeanSparta.Interval.add_exact : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.isBottom = false →
    b.isBottom = false →
      (a.val.lb ≠ BitVec.intMin n →
          b.val.lb ≠ BitVec.intMin n →
            (BitVec.intMin n).toInt < a.val.lb.toInt + b.val.lb.toInt ∧
              a.val.lb.toInt + b.val.lb.toInt ≤ (BitVec.intMax n).toInt) →
        (a.val.ub ≠ BitVec.intMax n →
            b.val.ub ≠ BitVec.intMax n →
              (BitVec.intMin n).toInt ≤ a.val.ub.toInt + b.val.ub.toInt ∧
                a.val.ub.toInt + b.val.ub.toInt < (BitVec.intMax n).toInt) →
          ∀ (z : Int), (a.add b).gamma z ↔ ∃ x y, a.gamma x ∧ b.gamma y ∧ x + y = z
-/
#guard_msgs in
#check @LeanSparta.Interval.add_exact

/--
info: @LeanSparta.Interval.add_eq_alpha : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.add b = LeanSparta.Interval.alpha fun z => ∃ x y, a.gamma x ∧ b.gamma y ∧ x + y = z
-/
#guard_msgs in
#check @LeanSparta.Interval.add_eq_alpha

/--
info: @LeanSparta.Interval.addNum_least : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n) (k : BitVec n),
  k ≠ BitVec.intMin n →
    k ≠ BitVec.intMax n →
      ∀ (c : LeanSparta.Interval n), (∀ (x : Int), a.gamma x → c.gamma (x + k.toInt)) → (a.addNum k).leq c = true
-/
#guard_msgs in
#check @LeanSparta.Interval.addNum_least

/--
info: @LeanSparta.Interval.addNum_zero : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n), 2 ≤ n → a.addNum 0 = a
-/
#guard_msgs in
#check @LeanSparta.Interval.addNum_zero

/--
info: @LeanSparta.Interval.not_forall_add_exact : ∀ {n : Nat} [inst : NeZero n],
  ¬∀ (a b : LeanSparta.Interval n) (z : Int), (a.add b).gamma z → ∃ x y, a.gamma x ∧ b.gamma y ∧ x + y = z
-/
#guard_msgs in
#check @LeanSparta.Interval.not_forall_add_exact

/--
info: @LeanSparta.Interval.not_forall_add_assoc : ∀ {n : Nat} [inst : NeZero n],
  2 ≤ n → ¬∀ (a b c : LeanSparta.Interval n), (a.add b).add c = a.add (b.add c)
-/
#guard_msgs in
#check @LeanSparta.Interval.not_forall_add_assoc

/--
info: @LeanSparta.Interval.not_forall_add_complete : ∀ {n : Nat} [inst : NeZero n],
  ¬∀ (S T : Int → Prop),
      (LeanSparta.Interval.alpha S).add (LeanSparta.Interval.alpha T) =
        LeanSparta.Interval.alpha fun z => ∃ x y, S x ∧ T y ∧ x + y = z
-/
#guard_msgs in
#check @LeanSparta.Interval.not_forall_add_complete

/--
info: @LeanSparta.Interval.gamma_finite : ∀ {n : Nat} [inst : NeZero n] (lb ub : BitVec n)
  (h : (BitVec.intMin n).slt lb = true ∧ lb.sle ub = true ∧ ub.slt (BitVec.intMax n) = true) (x : Int),
  (LeanSparta.Interval.finite lb ub h).gamma x ↔ lb.toInt ≤ x ∧ x ≤ ub.toInt
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_finite

/--
info: @LeanSparta.Interval.gamma_boundedBelow : ∀ {n : Nat} [inst : NeZero n] (lb : BitVec n)
  (h : (BitVec.intMin n).slt lb = true) (x : Int), (LeanSparta.Interval.boundedBelow lb h).gamma x ↔ lb.toInt ≤ x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_boundedBelow

/--
info: @LeanSparta.Interval.gamma_boundedAbove : ∀ {n : Nat} [inst : NeZero n] (ub : BitVec n)
  (h : ub.slt (BitVec.intMax n) = true) (x : Int), (LeanSparta.Interval.boundedAbove ub h).gamma x ↔ x ≤ ub.toInt
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_boundedAbove

/--
info: @LeanSparta.Interval.gamma_top : ∀ {n : Nat} [inst : NeZero n] (x : Int), LeanSparta.Interval.top.gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_top

/--
info: @LeanSparta.Interval.gamma_bottom : ∀ {n : Nat} [inst : NeZero n] (x : Int), ¬LeanSparta.Interval.bottom.gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_bottom

/--
info: @LeanSparta.Interval.gamma_high : ∀ {n : Nat} [inst : NeZero n] (x : Int),
  LeanSparta.Interval.high.gamma x ↔ (BitVec.intMax n).toInt ≤ x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_high

/--
info: @LeanSparta.Interval.gamma_low : ∀ {n : Nat} [inst : NeZero n] (x : Int),
  LeanSparta.Interval.low.gamma x ↔ x ≤ (BitVec.intMin n).toInt
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_low

/--
info: @LeanSparta.Interval.gamma_nonempty_iff : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  (∃ x, a.gamma x) ↔ a.isBottom = false
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_nonempty_iff

/--
info: @LeanSparta.Interval.isBottom_iff : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a.isBottom = true ↔ a = LeanSparta.Interval.bottom
-/
#guard_msgs in
#check @LeanSparta.Interval.isBottom_iff

/--
info: @LeanSparta.Interval.isTop_iff : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a.isTop = true ↔ a = LeanSparta.Interval.top
-/
#guard_msgs in
#check @LeanSparta.Interval.isTop_iff

/--
info: @LeanSparta.Interval.default_eq_top : ∀ {n : Nat} [inst : NeZero n], default = LeanSparta.Interval.top
-/
#guard_msgs in
#check @LeanSparta.Interval.default_eq_top

/--
info: @LeanSparta.Interval.lowerBound_sle_upperBound : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n)
  (h : a.isBottom = false), (a.lowerBound h).sle (a.upperBound h) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.lowerBound_sle_upperBound

/--
info: @LeanSparta.Interval.gamma_iff_bounds : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n)
  (h : a.isBottom = false) (x : Int),
  a.gamma x ↔
    (a.lowerBound h = BitVec.intMin n ∨ (a.lowerBound h).toInt ≤ x) ∧
      (a.upperBound h = BitVec.intMax n ∨ x ≤ (a.upperBound h).toInt)
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_iff_bounds

/--
info: @LeanSparta.Interval.gamma_lowerBound : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n)
  (h : a.isBottom = false), a.gamma (a.lowerBound h).toInt
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_lowerBound

/--
info: @LeanSparta.Interval.gamma_upperBound : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n)
  (h : a.isBottom = false), a.gamma (a.upperBound h).toInt
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_upperBound

/--
info: @LeanSparta.Interval.gamma_convex : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n) {x y z : Int},
  a.gamma x → a.gamma z → x ≤ y → y ≤ z → a.gamma y
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_convex

/--
info: @LeanSparta.Interval.leq_iff : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.leq b = true ↔ ∀ (x : Int), a.gamma x → b.gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_iff

/--
info: @LeanSparta.Interval.gamma_mono : ∀ {n : Nat} [inst : NeZero n] {a b : LeanSparta.Interval n},
  a.leq b = true → ∀ (x : Int), a.gamma x → b.gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_mono

/--
info: @LeanSparta.Interval.leq_refl : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n), a.leq a = true
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_refl

/--
info: @LeanSparta.Interval.leq_trans : ∀ {n : Nat} [inst : NeZero n] {a b c : LeanSparta.Interval n},
  a.leq b = true → b.leq c = true → a.leq c = true
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_trans

/--
info: @LeanSparta.Interval.leq_antisymm : ∀ {n : Nat} [inst : NeZero n] {a b : LeanSparta.Interval n},
  a.leq b = true → b.leq a = true → a = b
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_antisymm

/--
info: @LeanSparta.Interval.equals_iff_leq : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.equals b = true ↔ a.leq b = true ∧ b.leq a = true
-/
#guard_msgs in
#check @LeanSparta.Interval.equals_iff_leq

/--
info: @LeanSparta.Interval.gamma_injective : ∀ {n : Nat} [inst : NeZero n] {a b : LeanSparta.Interval n},
  (∀ (x : Int), a.gamma x ↔ b.gamma x) → a = b
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_injective

/--
info: @LeanSparta.Interval.leq_top : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a.leq LeanSparta.Interval.top = true
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_top

/--
info: @LeanSparta.Interval.bottom_ne_top : ∀ {n : Nat} [inst : NeZero n], LeanSparta.Interval.bottom ≠ LeanSparta.Interval.top
-/
#guard_msgs in
#check @LeanSparta.Interval.bottom_ne_top

/--
info: @LeanSparta.Interval.bottom_leq : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  LeanSparta.Interval.bottom.leq a = true
-/
#guard_msgs in
#check @LeanSparta.Interval.bottom_leq

/--
info: @LeanSparta.Interval.equals_iff : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n), a.equals b = true ↔ a = b
-/
#guard_msgs in
#check @LeanSparta.Interval.equals_iff

/--
info: @LeanSparta.Interval.beq_eq_equals : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n), (a == b) = a.equals b
-/
#guard_msgs in
#check @LeanSparta.Interval.beq_eq_equals

/--
info: @LeanSparta.Interval.bne_eq_not_equals : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  (a != b) = !a.equals b
-/
#guard_msgs in
#check @LeanSparta.Interval.bne_eq_not_equals

/--
info: @LeanSparta.Interval.eq_constructor : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a = LeanSparta.Interval.bottom ∨
    a = LeanSparta.Interval.top ∨
      (∃ lb h, a = LeanSparta.Interval.boundedBelow lb h) ∨
        (∃ ub h, a = LeanSparta.Interval.boundedAbove ub h) ∨ ∃ lb ub h, a = LeanSparta.Interval.finite lb ub h
-/
#guard_msgs in
#check @LeanSparta.Interval.eq_constructor

/--
info: @LeanSparta.Interval.alpha_leq_iff : ∀ {n : Nat} [inst : NeZero n] (S : Int → Prop) (a : LeanSparta.Interval n),
  (LeanSparta.Interval.alpha S).leq a = true ↔ ∀ (x : Int), S x → a.gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.alpha_leq_iff

/--
info: @LeanSparta.Interval.gamma_alpha : ∀ {n : Nat} [inst : NeZero n] (S : Int → Prop) {x : Int},
  S x → (LeanSparta.Interval.alpha S).gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_alpha

/--
info: @LeanSparta.Interval.alpha_gamma : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  LeanSparta.Interval.alpha a.gamma = a
-/
#guard_msgs in
#check @LeanSparta.Interval.alpha_gamma

/--
info: @LeanSparta.Interval.alpha_mono : ∀ {n : Nat} [inst : NeZero n] {S T : Int → Prop},
  (∀ (x : Int), S x → T x) → (LeanSparta.Interval.alpha S).leq (LeanSparta.Interval.alpha T) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.alpha_mono

/-- Lean's `=` on intervals, which is the C++ `equals` (`equals_iff`), is
decidable. -/
example {n : Nat} [NeZero n] : DecidableEq (LeanSparta.Interval n) := inferInstance

/-! Join, meet, widening and narrowing of intervals, arbitrary bounds,
stabilization, and the laws of an abstract domain. -/

/--
info: @LeanSparta.Interval.leq_join_left : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.leq (a.join b) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_join_left

/--
info: @LeanSparta.Interval.leq_join_right : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  b.leq (a.join b) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_join_right

/--
info: @LeanSparta.Interval.join_least : ∀ {n : Nat} [inst : NeZero n] {a b c : LeanSparta.Interval n},
  a.leq c = true → b.leq c = true → (a.join b).leq c = true
-/
#guard_msgs in
#check @LeanSparta.Interval.join_least

/--
info: @LeanSparta.Interval.join_leq_iff : ∀ {n : Nat} [inst : NeZero n] {a b c : LeanSparta.Interval n},
  (a.join b).leq c = true ↔ a.leq c = true ∧ b.leq c = true
-/
#guard_msgs in
#check @LeanSparta.Interval.join_leq_iff

/--
info: @LeanSparta.Interval.join_comm : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n), a.join b = b.join a
-/
#guard_msgs in
#check @LeanSparta.Interval.join_comm

/--
info: @LeanSparta.Interval.gamma_join_superset : ∀ {n : Nat} [inst : NeZero n] {a b : LeanSparta.Interval n} {x : Int},
  a.gamma x ∨ b.gamma x → (a.join b).gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_join_superset

/--
info: @LeanSparta.Interval.join_eq_alpha : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.join b = LeanSparta.Interval.alpha fun x => a.gamma x ∨ b.gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.join_eq_alpha

/--
info: @LeanSparta.Interval.join_self : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n), a.join a = a
-/
#guard_msgs in
#check @LeanSparta.Interval.join_self

/--
info: @LeanSparta.Interval.join_bottom_left : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  LeanSparta.Interval.bottom.join a = a
-/
#guard_msgs in
#check @LeanSparta.Interval.join_bottom_left

/--
info: @LeanSparta.Interval.join_bottom_right : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a.join LeanSparta.Interval.bottom = a
-/
#guard_msgs in
#check @LeanSparta.Interval.join_bottom_right

/--
info: @LeanSparta.Interval.gamma_meet_iff : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n) (x : Int),
  (a.meet b).gamma x ↔ a.gamma x ∧ b.gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_meet_iff

/--
info: @LeanSparta.Interval.gamma_meet : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n) (x : Int),
  a.gamma x → b.gamma x → (a.meet b).gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_meet

/--
info: @LeanSparta.Interval.meet_leq_left : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  (a.meet b).leq a = true
-/
#guard_msgs in
#check @LeanSparta.Interval.meet_leq_left

/--
info: @LeanSparta.Interval.meet_leq_right : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  (a.meet b).leq b = true
-/
#guard_msgs in
#check @LeanSparta.Interval.meet_leq_right

/--
info: @LeanSparta.Interval.meet_greatest : ∀ {n : Nat} [inst : NeZero n] {a b c : LeanSparta.Interval n},
  c.leq a = true → c.leq b = true → c.leq (a.meet b) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.meet_greatest

/--
info: @LeanSparta.Interval.leq_meet_iff : ∀ {n : Nat} [inst : NeZero n] {a b c : LeanSparta.Interval n},
  c.leq (a.meet b) = true ↔ c.leq a = true ∧ c.leq b = true
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_meet_iff

/--
info: @LeanSparta.Interval.meet_comm : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n), a.meet b = b.meet a
-/
#guard_msgs in
#check @LeanSparta.Interval.meet_comm

/--
info: @LeanSparta.Interval.meet_self : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n), a.meet a = a
-/
#guard_msgs in
#check @LeanSparta.Interval.meet_self

/--
info: @LeanSparta.Interval.meet_top_left : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  LeanSparta.Interval.top.meet a = a
-/
#guard_msgs in
#check @LeanSparta.Interval.meet_top_left

/--
info: @LeanSparta.Interval.meet_top_right : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a.meet LeanSparta.Interval.top = a
-/
#guard_msgs in
#check @LeanSparta.Interval.meet_top_right

/--
info: @LeanSparta.Interval.meet_bottom_left : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  LeanSparta.Interval.bottom.meet a = LeanSparta.Interval.bottom
-/
#guard_msgs in
#check @LeanSparta.Interval.meet_bottom_left

/--
info: @LeanSparta.Interval.meet_bottom_right : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a.meet LeanSparta.Interval.bottom = LeanSparta.Interval.bottom
-/
#guard_msgs in
#check @LeanSparta.Interval.meet_bottom_right

/--
info: @LeanSparta.Interval.leq_alpha_union : ∀ {n : Nat} [inst : NeZero n] {ι : Type} (a : ι → LeanSparta.Interval n) (i : ι),
  (a i).leq (LeanSparta.Interval.alpha fun x => ∃ j, (a j).gamma x) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_alpha_union

/--
info: @LeanSparta.Interval.alpha_union_least : ∀ {n : Nat} [inst : NeZero n] {ι : Type} (a : ι → LeanSparta.Interval n)
  {b : LeanSparta.Interval n},
  (∀ (i : ι), (a i).leq b = true) → (LeanSparta.Interval.alpha fun x => ∃ j, (a j).gamma x).leq b = true
-/
#guard_msgs in
#check @LeanSparta.Interval.alpha_union_least

/--
info: @LeanSparta.Interval.alpha_inter_leq : ∀ {n : Nat} [inst : NeZero n] {ι : Type} (a : ι → LeanSparta.Interval n) (i : ι),
  (LeanSparta.Interval.alpha fun x => ∀ (j : ι), (a j).gamma x).leq (a i) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.alpha_inter_leq

/--
info: @LeanSparta.Interval.alpha_inter_greatest : ∀ {n : Nat} [inst : NeZero n] {ι : Type} (a : ι → LeanSparta.Interval n)
  {b : LeanSparta.Interval n},
  (∀ (i : ι), b.leq (a i) = true) → b.leq (LeanSparta.Interval.alpha fun x => ∀ (j : ι), (a j).gamma x) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.alpha_inter_greatest

/--
info: @LeanSparta.Interval.leq_widen_left : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.leq (a.widen b) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_widen_left

/--
info: @LeanSparta.Interval.leq_widen_right : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  b.leq (a.widen b) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_widen_right

/--
info: @LeanSparta.Interval.gamma_widen : ∀ {n : Nat} [inst : NeZero n] {a b : LeanSparta.Interval n} {x : Int},
  a.gamma x ∨ b.gamma x → (a.widen b).gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_widen

/--
info: @LeanSparta.Interval.widen_lb : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.isBottom = false → (a.widen b).val.lb = if b.val.lb.slt a.val.lb = true then BitVec.intMin n else a.val.lb
-/
#guard_msgs in
#check @LeanSparta.Interval.widen_lb

/--
info: @LeanSparta.Interval.widen_ub : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.isBottom = false → (a.widen b).val.ub = if a.val.ub.slt b.val.ub = true then BitVec.intMax n else a.val.ub
-/
#guard_msgs in
#check @LeanSparta.Interval.widen_ub

/--
info: @LeanSparta.Interval.widen_stable : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.widen b ≠ a → (a.widen b).rank < a.rank
-/
#guard_msgs in
#check @LeanSparta.Interval.widen_stable

/--
info: @LeanSparta.Interval.widen_self : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n), a.widen a = a
-/
#guard_msgs in
#check @LeanSparta.Interval.widen_self

/--
info: @LeanSparta.Interval.widen_bottom_left : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  LeanSparta.Interval.bottom.widen a = a
-/
#guard_msgs in
#check @LeanSparta.Interval.widen_bottom_left

/--
info: @LeanSparta.Interval.widen_bottom_right : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a.widen LeanSparta.Interval.bottom = a
-/
#guard_msgs in
#check @LeanSparta.Interval.widen_bottom_right

/--
info: @LeanSparta.Interval.narrow_leq_left : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  (a.narrow b).leq a = true
-/
#guard_msgs in
#check @LeanSparta.Interval.narrow_leq_left

/--
info: @LeanSparta.Interval.meet_leq_narrow : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  (a.meet b).leq (a.narrow b) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.meet_leq_narrow

/--
info: @LeanSparta.Interval.leq_narrow_of_leq : ∀ {n : Nat} [inst : NeZero n] {a b : LeanSparta.Interval n},
  b.leq a = true → b.leq (a.narrow b) = true
-/
#guard_msgs in
#check @LeanSparta.Interval.leq_narrow_of_leq

/--
info: @LeanSparta.Interval.gamma_narrow : ∀ {n : Nat} [inst : NeZero n] {a b : LeanSparta.Interval n} {x : Int},
  a.gamma x → b.gamma x → (a.narrow b).gamma x
-/
#guard_msgs in
#check @LeanSparta.Interval.gamma_narrow

/--
info: @LeanSparta.Interval.narrow_lb : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  (a.narrow b).isBottom = false → (a.narrow b).val.lb = if a.val.lb = BitVec.intMin n then b.val.lb else a.val.lb
-/
#guard_msgs in
#check @LeanSparta.Interval.narrow_lb

/--
info: @LeanSparta.Interval.narrow_ub : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  (a.narrow b).isBottom = false → (a.narrow b).val.ub = if a.val.ub = BitVec.intMax n then b.val.ub else a.val.ub
-/
#guard_msgs in
#check @LeanSparta.Interval.narrow_ub

/--
info: @LeanSparta.Interval.narrow_stable : ∀ {n : Nat} [inst : NeZero n] (a b : LeanSparta.Interval n),
  a.narrow b ≠ a → a.rank < (a.narrow b).rank
-/
#guard_msgs in
#check @LeanSparta.Interval.narrow_stable

/--
info: @LeanSparta.Interval.narrow_self : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n), a.narrow a = a
-/
#guard_msgs in
#check @LeanSparta.Interval.narrow_self

/--
info: @LeanSparta.Interval.narrow_top_left : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  LeanSparta.Interval.top.narrow a = a
-/
#guard_msgs in
#check @LeanSparta.Interval.narrow_top_left

/--
info: @LeanSparta.Interval.narrow_top_right : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a.narrow LeanSparta.Interval.top = a
-/
#guard_msgs in
#check @LeanSparta.Interval.narrow_top_right

/--
info: @LeanSparta.Interval.narrow_bottom_left : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  LeanSparta.Interval.bottom.narrow a = LeanSparta.Interval.bottom
-/
#guard_msgs in
#check @LeanSparta.Interval.narrow_bottom_left

/--
info: @LeanSparta.Interval.narrow_bottom_right : ∀ {n : Nat} [inst : NeZero n] (a : LeanSparta.Interval n),
  a.narrow LeanSparta.Interval.bottom = LeanSparta.Interval.bottom
-/
#guard_msgs in
#check @LeanSparta.Interval.narrow_bottom_right

/--
info: @LeanSparta.Interval.widen_stabilizes : ∀ {n : Nat} [inst : NeZero n] {x y : Nat → LeanSparta.Interval n},
  (∀ (i : Nat), x (i + 1) = (x i).widen (y (i + 1))) → ∃ N, ∀ (i : Nat), N ≤ i → x i = x N
-/
#guard_msgs in
#check @LeanSparta.Interval.widen_stabilizes

/--
info: @LeanSparta.Interval.narrow_stabilizes : ∀ {n : Nat} [inst : NeZero n] {x y : Nat → LeanSparta.Interval n},
  (∀ (i : Nat), x (i + 1) = (x i).narrow (y (i + 1))) → ∃ N, ∀ (i : Nat), N ≤ i → x i = x N
-/
#guard_msgs in
#check @LeanSparta.Interval.narrow_stabilizes

/-! ## The definitions the statements name

The statements above name these definitions without unfolding them, so they
do not pin what the definitions say; these do. A recursive definition is
pinned by its unfolding equation (`eq_def`), since `#print` shows only its
compiled recursor. -/

/--
info: @LeanSparta.Tree.WF.eq_def : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (x : LeanSparta.Tree K α),
  x.WF =
    match x with
    | LeanSparta.Tree.nil => True
    | LeanSparta.Tree.leaf k v => True
    | LeanSparta.Tree.br p m l r =>
      LeanSparta.PatriciaKey.IsBit m ∧
        p &&& m - 1 = p ∧
          l ≠ LeanSparta.Tree.nil ∧
            r ≠ LeanSparta.Tree.nil ∧
              l.WF ∧
                r.WF ∧
                  LeanSparta.Tree.AllKeys (LeanSparta.Tree.InLeft p m) l ∧
                    LeanSparta.Tree.AllKeys (LeanSparta.Tree.InRight p m) r
-/
#guard_msgs in
#check @LeanSparta.Tree.WF.eq_def

/--
info: @LeanSparta.Tree.AllKeys.eq_def : ∀ {K α : Type} (P : K → Prop) (x : LeanSparta.Tree K α),
  LeanSparta.Tree.AllKeys P x =
    match x with
    | LeanSparta.Tree.nil => True
    | LeanSparta.Tree.leaf k v => P k
    | LeanSparta.Tree.br p m l r => LeanSparta.Tree.AllKeys P l ∧ LeanSparta.Tree.AllKeys P r
-/
#guard_msgs in
#check @LeanSparta.Tree.AllKeys.eq_def

/--
info: @LeanSparta.Tree.find?.eq_def : ∀ {K α : Type} [inst : LeanSparta.PatriciaKey K] (x : LeanSparta.Tree K α) (x_1 : K),
  x.find? x_1 =
    match x, x_1 with
    | LeanSparta.Tree.nil, x => none
    | LeanSparta.Tree.leaf k' v, k => if k = k' then some v else none
    | LeanSparta.Tree.br p m l r, k => if k &&& m = 0 then l.find? k else r.find? k
-/
#guard_msgs in
#check @LeanSparta.Tree.find?.eq_def

/--
info: def LeanSparta.PatriciaKey.IsBit : {K : Type} → [LeanSparta.PatriciaKey K] → K → Prop :=
fun {K} [LeanSparta.PatriciaKey K] m => ∃ i, LeanSparta.PatriciaKey.BitAt m i
-/
#guard_msgs in
#print LeanSparta.PatriciaKey.IsBit

/--
info: structure LeanSparta.PatriciaKey.BitAt {K : Type} [LeanSparta.PatriciaKey K] (m : K) (i : Nat) : Prop
number of parameters: 4
fields:
  LeanSparta.PatriciaKey.BitAt.lt : i < LeanSparta.PatriciaKey.width K
  LeanSparta.PatriciaKey.BitAt.eq : LeanSparta.PatriciaKey.toBitVec m = BitVec.twoPow (LeanSparta.PatriciaKey.width K) i
constructor:
  LeanSparta.PatriciaKey.BitAt.mk {K : Type} [LeanSparta.PatriciaKey K] {m : K} {i : Nat}
    (lt : i < LeanSparta.PatriciaKey.width K)
    (eq : LeanSparta.PatriciaKey.toBitVec m = BitVec.twoPow (LeanSparta.PatriciaKey.width K) i) :
    LeanSparta.PatriciaKey.BitAt m i
-/
#guard_msgs in
#print LeanSparta.PatriciaKey.BitAt

/--
info: inductive LeanSparta.Tree : Type → Type → Type
number of parameters: 2
constructors:
LeanSparta.Tree.nil : {K α : Type} → LeanSparta.Tree K α
LeanSparta.Tree.leaf : {K α : Type} → K → α → LeanSparta.Tree K α
LeanSparta.Tree.br : {K α : Type} → K → K → LeanSparta.Tree K α → LeanSparta.Tree K α → LeanSparta.Tree K α
-/
#guard_msgs in
#print LeanSparta.Tree

/--
info: def LeanSparta.Tree.contains : {K α : Type} → [LeanSparta.PatriciaKey K] → LeanSparta.Tree K α → K → Bool :=
fun {K α} [LeanSparta.PatriciaKey K] t k => (t.find? k).isSome
-/
#guard_msgs in
#print LeanSparta.Tree.contains

/--
info: @LeanSparta.Tree.toList.eq_def : ∀ {K α : Type} (x : LeanSparta.Tree K α),
  x.toList =
    match x with
    | LeanSparta.Tree.nil => []
    | LeanSparta.Tree.leaf k v => [(k, v)]
    | LeanSparta.Tree.br p m l r => l.toList ++ r.toList
-/
#guard_msgs in
#check @LeanSparta.Tree.toList.eq_def

/--
info: @LeanSparta.Tree.size.eq_def : ∀ {K α : Type} (x : LeanSparta.Tree K α),
  x.size =
    match x with
    | LeanSparta.Tree.nil => 0
    | LeanSparta.Tree.leaf k v => 1
    | LeanSparta.Tree.br p m l r => l.size + r.size
-/
#guard_msgs in
#check @LeanSparta.Tree.size.eq_def

/--
info: inductive LeanSparta.Tree.DefaultKind : Type
number of parameters: 0
constructors:
LeanSparta.Tree.DefaultKind.bottom : LeanSparta.Tree.DefaultKind
LeanSparta.Tree.DefaultKind.top : LeanSparta.Tree.DefaultKind
-/
#guard_msgs in
#print LeanSparta.Tree.DefaultKind

/-! The key class, and the instance each key type gets with the fields the
class's laws leave open: the width and the bits. -/

/--
info: class LeanSparta.PatriciaKey (K : Type) : Type
number of parameters: 1
parents:
  LeanSparta.PatriciaKey.toAndOp : AndOp K
  LeanSparta.PatriciaKey.toXorOp : XorOp K
  LeanSparta.PatriciaKey.toComplement : Complement K
  LeanSparta.PatriciaKey.toAdd : Add K
  LeanSparta.PatriciaKey.toSub : Sub K
  LeanSparta.PatriciaKey.toLT : LT K
fields:
  AndOp.and : K → K → K
  XorOp.xor : K → K → K
  Complement.complement : K → K
  Add.add : K → K → K
  Sub.sub : K → K → K
  LT.lt : K → K → Prop
  LeanSparta.PatriciaKey.zero : K
  LeanSparta.PatriciaKey.one : K
  LeanSparta.PatriciaKey.width : Nat
  LeanSparta.PatriciaKey.toBitVec : K → BitVec (LeanSparta.PatriciaKey.width K)
  LeanSparta.PatriciaKey.decEq : DecidableEq K
  LeanSparta.PatriciaKey.decLt : (a b : K) → Decidable (a < b)
  LeanSparta.PatriciaKey.toBitVec_inj : ∀ {a b : K},
      LeanSparta.PatriciaKey.toBitVec a = LeanSparta.PatriciaKey.toBitVec b → a = b
  LeanSparta.PatriciaKey.toBitVec_and : ∀ (a b : K),
      LeanSparta.PatriciaKey.toBitVec (a &&& b) =
        LeanSparta.PatriciaKey.toBitVec a &&& LeanSparta.PatriciaKey.toBitVec b
  LeanSparta.PatriciaKey.toBitVec_xor : ∀ (a b : K),
      LeanSparta.PatriciaKey.toBitVec (a ^^^ b) =
        LeanSparta.PatriciaKey.toBitVec a ^^^ LeanSparta.PatriciaKey.toBitVec b
  LeanSparta.PatriciaKey.toBitVec_not : ∀ (a : K),
      LeanSparta.PatriciaKey.toBitVec (~~~a) = ~~~LeanSparta.PatriciaKey.toBitVec a
  LeanSparta.PatriciaKey.toBitVec_add : ∀ (a b : K),
      LeanSparta.PatriciaKey.toBitVec (a + b) = LeanSparta.PatriciaKey.toBitVec a + LeanSparta.PatriciaKey.toBitVec b
  LeanSparta.PatriciaKey.toBitVec_sub : ∀ (a b : K),
      LeanSparta.PatriciaKey.toBitVec (a - b) = LeanSparta.PatriciaKey.toBitVec a - LeanSparta.PatriciaKey.toBitVec b
  LeanSparta.PatriciaKey.toBitVec_zero : LeanSparta.PatriciaKey.toBitVec LeanSparta.PatriciaKey.zero =
      0#(LeanSparta.PatriciaKey.width K)
  LeanSparta.PatriciaKey.toBitVec_one : LeanSparta.PatriciaKey.toBitVec LeanSparta.PatriciaKey.one =
      1#(LeanSparta.PatriciaKey.width K)
  LeanSparta.PatriciaKey.lt_iff : ∀ (a b : K),
      a < b ↔ LeanSparta.PatriciaKey.toBitVec a < LeanSparta.PatriciaKey.toBitVec b
constructor:
  LeanSparta.PatriciaKey.mk {K : Type} [toAndOp : AndOp K] [toXorOp : XorOp K] [toComplement : Complement K]
    [toAdd : Add K] [toSub : Sub K] [toLT : LT K] (zero one : K) (width : Nat) (toBitVec : K → BitVec width)
    (decEq : DecidableEq K) (decLt : (a b : K) → Decidable (a < b))
    (toBitVec_inj : ∀ {a b : K}, toBitVec a = toBitVec b → a = b)
    (toBitVec_and : ∀ (a b : K), toBitVec (a &&& b) = toBitVec a &&& toBitVec b)
    (toBitVec_xor : ∀ (a b : K), toBitVec (a ^^^ b) = toBitVec a ^^^ toBitVec b)
    (toBitVec_not : ∀ (a : K), toBitVec (~~~a) = ~~~toBitVec a)
    (toBitVec_add : ∀ (a b : K), toBitVec (a + b) = toBitVec a + toBitVec b)
    (toBitVec_sub : ∀ (a b : K), toBitVec (a - b) = toBitVec a - toBitVec b) (toBitVec_zero : toBitVec zero = 0#width)
    (toBitVec_one : toBitVec one = 1#width) (lt_iff : ∀ (a b : K), a < b ↔ toBitVec a < toBitVec b) :
    LeanSparta.PatriciaKey K
field notation resolution order:
  LeanSparta.PatriciaKey, AndOp, XorOp, Complement, Add, Sub, LT
-/
#guard_msgs in
#print LeanSparta.PatriciaKey

/-- info: LeanSparta.instPatriciaKeyUInt32 -/
#guard_msgs in
#synth LeanSparta.PatriciaKey UInt32

example : LeanSparta.PatriciaKey.width UInt32 = 32 := rfl
example : (LeanSparta.PatriciaKey.toBitVec : UInt32 → BitVec 32) = UInt32.toBitVec := rfl

/-- info: LeanSparta.instPatriciaKeyUInt64 -/
#guard_msgs in
#synth LeanSparta.PatriciaKey UInt64

example : LeanSparta.PatriciaKey.width UInt64 = 64 := rfl
example : (LeanSparta.PatriciaKey.toBitVec : UInt64 → BitVec 64) = UInt64.toBitVec := rfl

/--
info: def LeanSparta.Tree.unionOpt : {α : Type} → (α → α → Option α) → Option α → Option α → Option α :=
fun {α} f x x_1 =>
  match x, x_1 with
  | none, y => y
  | x, none => x
  | some a, some b => f a b
-/
#guard_msgs in
#print LeanSparta.Tree.unionOpt

/--
info: def LeanSparta.Tree.interOpt : {α : Type} → (α → α → Option α) → Option α → Option α → Option α :=
fun {α} f x x_1 =>
  match x, x_1 with
  | some a, some b => f a b
  | x, x_2 => none
-/
#guard_msgs in
#print LeanSparta.Tree.interOpt

/--
info: def LeanSparta.Tree.diffOpt : {α : Type} → (α → α → Option α) → Option α → Option α → Option α :=
fun {α} f x x_1 =>
  match x, x_1 with
  | some a, none => some a
  | some a, some b => f a b
  | none, x => none
-/
#guard_msgs in
#print LeanSparta.Tree.diffOpt

/--
info: def LeanSparta.Tree.leqOpt : {α : Type} → (α → α → Bool) → LeanSparta.Tree.DefaultKind → Option α → Option α → Bool :=
fun {α} le kind x x_1 =>
  match x, x_1 with
  | none, none => true
  | some val, none => kind == LeanSparta.Tree.DefaultKind.top
  | none, some val => kind == LeanSparta.Tree.DefaultKind.bottom
  | some a, some b => le a b
-/
#guard_msgs in
#print LeanSparta.Tree.leqOpt

/--
info: def LeanSparta.Tree.EqTestSound : {β : Type} → (β → β → Bool) → Prop :=
fun {β} test => ∀ (a b : β), test a b = true → a = b
-/
#guard_msgs in
#print LeanSparta.Tree.EqTestSound

/--
info: @LeanSparta.Tree.AllV.eq_def : ∀ {K α : Type} (P : α → Prop) (x : LeanSparta.Tree K α),
  LeanSparta.Tree.AllV P x =
    match x with
    | LeanSparta.Tree.nil => True
    | LeanSparta.Tree.leaf k v => P v
    | LeanSparta.Tree.br p m l r => LeanSparta.Tree.AllV P l ∧ LeanSparta.Tree.AllV P r
-/
#guard_msgs in
#check @LeanSparta.Tree.AllV.eq_def

/-! The map and set types, and the reads the statements above use to say
what a map or set holds. -/

/--
info: structure LeanSparta.Map (K α : Type) [LeanSparta.PatriciaKey K] (d : α) : Type
number of parameters: 4
fields:
  LeanSparta.Map.tree : LeanSparta.Tree K α
  LeanSparta.Map.wf : self.tree.WF
  LeanSparta.Map.noDefault : LeanSparta.Tree.AllV (fun x => x ≠ d) self.tree
constructor:
  LeanSparta.Map.mk {K α : Type} [LeanSparta.PatriciaKey K] {d : α} (tree : LeanSparta.Tree K α) (wf : tree.WF)
    (noDefault : LeanSparta.Tree.AllV (fun x => x ≠ d) tree) : LeanSparta.Map K α d
-/
#guard_msgs in
#print LeanSparta.Map

/--
info: structure LeanSparta.Set (K : Type) [LeanSparta.PatriciaKey K] : Type
number of parameters: 2
fields:
  LeanSparta.Set.tree : LeanSparta.Tree K Unit
  LeanSparta.Set.wf : self.tree.WF
constructor:
  LeanSparta.Set.mk {K : Type} [LeanSparta.PatriciaKey K] (tree : LeanSparta.Tree K Unit) (wf : tree.WF) :
    LeanSparta.Set K
-/
#guard_msgs in
#print LeanSparta.Set

/--
info: def LeanSparta.Map.find? : {K α : Type} →
  [inst : LeanSparta.PatriciaKey K] → {d : α} → LeanSparta.Map K α d → K → Option α :=
fun {K α} [LeanSparta.PatriciaKey K] {d} m k => m.tree.find? k
-/
#guard_msgs in
#print LeanSparta.Map.find?

/--
info: def LeanSparta.Map.get : {K α : Type} → [inst : LeanSparta.PatriciaKey K] → {d : α} → LeanSparta.Map K α d → K → α :=
fun {K α} [LeanSparta.PatriciaKey K] {d} m k => (m.find? k).getD d
-/
#guard_msgs in
#print LeanSparta.Map.get

/--
info: def LeanSparta.Map.toList : {K α : Type} →
  [inst : LeanSparta.PatriciaKey K] → {d : α} → LeanSparta.Map K α d → List (K × α) :=
fun {K α} [LeanSparta.PatriciaKey K] {d} m => m.tree.toList
-/
#guard_msgs in
#print LeanSparta.Map.toList

/--
info: def LeanSparta.Set.contains : {K : Type} → [inst : LeanSparta.PatriciaKey K] → LeanSparta.Set K → K → Bool :=
fun {K} [LeanSparta.PatriciaKey K] s k => s.tree.contains k
-/
#guard_msgs in
#print LeanSparta.Set.contains

/--
info: def LeanSparta.Set.toList : {K : Type} → [inst : LeanSparta.PatriciaKey K] → LeanSparta.Set K → List K :=
fun {K} [LeanSparta.PatriciaKey K] s => List.map Prod.fst s.tree.toList
-/
#guard_msgs in
#print LeanSparta.Set.toList

/--
info: def LeanSparta.Set.hash : {K : Type} →
  [inst : LeanSparta.PatriciaKey K] → (K → UInt64) → (UInt64 → UInt64 → UInt64) → LeanSparta.Set K → UInt64 :=
fun {K} [LeanSparta.PatriciaKey K] keyHash combine s => LeanSparta.Set.hash.go keyHash combine s.tree
-/
#guard_msgs in
#print LeanSparta.Set.hash

/--
info: @LeanSparta.Set.hash.go.eq_def : ∀ {K : Type} (keyHash : K → UInt64) (combine : UInt64 → UInt64 → UInt64)
  (a : LeanSparta.Tree K Unit),
  LeanSparta.Set.hash.go keyHash combine a =
    match a with
    | LeanSparta.Tree.nil => 0
    | LeanSparta.Tree.leaf k v => keyHash k
    | LeanSparta.Tree.br p m l r =>
      combine (combine (combine (combine 0 (keyHash p)) (keyHash m)) (LeanSparta.Set.hash.go keyHash combine l))
        (LeanSparta.Set.hash.go keyHash combine r)
-/
#guard_msgs in
#check @LeanSparta.Set.hash.go.eq_def

/--
info: def LeanSparta.Map.isEmpty : {K α : Type} → [inst : LeanSparta.PatriciaKey K] → {d : α} → LeanSparta.Map K α d → Bool :=
fun {K α} [LeanSparta.PatriciaKey K] {d} m =>
  match m.tree with
  | LeanSparta.Tree.nil => true
  | x => false
-/
#guard_msgs in
#print LeanSparta.Map.isEmpty

/--
info: def LeanSparta.Set.isEmpty : {K : Type} → [inst : LeanSparta.PatriciaKey K] → LeanSparta.Set K → Bool :=
fun {K} [LeanSparta.PatriciaKey K] s =>
  match s.tree with
  | LeanSparta.Tree.nil => true
  | x => false
-/
#guard_msgs in
#print LeanSparta.Set.isEmpty

/--
info: def LeanSparta.Map.size : {K α : Type} → [inst : LeanSparta.PatriciaKey K] → {d : α} → LeanSparta.Map K α d → Nat :=
fun {K α} [LeanSparta.PatriciaKey K] {d} m => m.tree.size
-/
#guard_msgs in
#print LeanSparta.Map.size

/--
info: def LeanSparta.Set.size : {K : Type} → [inst : LeanSparta.PatriciaKey K] → LeanSparta.Set K → Nat :=
fun {K} [LeanSparta.PatriciaKey K] s => s.tree.size
-/
#guard_msgs in
#print LeanSparta.Set.size

/--
info: def LeanSparta.Map.fold : {K α : Type} →
  [inst : LeanSparta.PatriciaKey K] → {d : α} → {β : Type} → (β → K → α → β) → β → LeanSparta.Map K α d → β :=
fun {K α} [LeanSparta.PatriciaKey K] {d} {β} f init m => LeanSparta.Tree.fold f init m.tree
-/
#guard_msgs in
#print LeanSparta.Map.fold

/--
info: def LeanSparta.Set.fold : {K : Type} →
  [inst : LeanSparta.PatriciaKey K] → {β : Type} → (β → K → β) → β → LeanSparta.Set K → β :=
fun {K} [LeanSparta.PatriciaKey K] {β} f init s => LeanSparta.Tree.fold (fun acc k x => f acc k) init s.tree
-/
#guard_msgs in
#print LeanSparta.Set.fold

/--
info: def LeanSparta.Set.singleton? : {K : Type} → [inst : LeanSparta.PatriciaKey K] → LeanSparta.Set K → Option K :=
fun {K} [LeanSparta.PatriciaKey K] s => s.tree.leafKey?
-/
#guard_msgs in
#print LeanSparta.Set.singleton?

/--
info: def LeanSparta.Map.empty : {K α : Type} → [inst : LeanSparta.PatriciaKey K] → {d : α} → LeanSparta.Map K α d :=
fun {K α} [LeanSparta.PatriciaKey K] {d} => { tree := LeanSparta.Tree.nil, wf := trivial, noDefault := trivial }
-/
#guard_msgs in
#print LeanSparta.Map.empty

/--
info: def LeanSparta.Set.empty : {K : Type} → [inst : LeanSparta.PatriciaKey K] → LeanSparta.Set K :=
fun {K} [LeanSparta.PatriciaKey K] => { tree := LeanSparta.Tree.nil, wf := trivial }
-/
#guard_msgs in
#print LeanSparta.Set.empty

/--
info: @LeanSparta.Tree.leafKey?.eq_def : ∀ {K α : Type} (x : LeanSparta.Tree K α),
  x.leafKey? =
    match x with
    | LeanSparta.Tree.leaf k v => some k
    | x => none
-/
#guard_msgs in
#check @LeanSparta.Tree.leafKey?.eq_def

/-! ## The conditions on combining functions

The statements above name these conditions without unfolding them, so they
do not pin what the conditions say; these do. -/

/--
info: def LeanSparta.Idempotent : {α : Type} → (α → α → α) → Prop :=
fun {α} f => ∀ (x : α), f x x = x
-/
#guard_msgs in
#print LeanSparta.Idempotent

/--
info: def LeanSparta.DefaultIsIdentity : {α : Type} → α → (α → α → α) → Prop :=
fun {α} d f => ∀ (x : α), f d x = x ∧ f x d = x
-/
#guard_msgs in
#print LeanSparta.DefaultIsIdentity

/--
info: def LeanSparta.SelfDiffIsDefault : {α : Type} → α → (α → α → α) → Prop :=
fun {α} d f => ∀ (x : α), f x x = d
-/
#guard_msgs in
#print LeanSparta.SelfDiffIsDefault

/--
info: def LeanSparta.DefaultAbsorbs : {α : Type} → α → (α → α → α) → Prop :=
fun {α} d f => ∀ (x : α), f d x = d
-/
#guard_msgs in
#print LeanSparta.DefaultAbsorbs

/-! ## The interval model

The definitions of the interval model: the representation, its invariant
and meaning, the constructors, the queries, addition, and the lattice
operations with the signed minimum and maximum they use. -/

/--
info: structure LeanSparta.Interval.Raw (n : Nat) : Type
number of parameters: 1
fields:
  LeanSparta.Interval.Raw.lb : BitVec n
  LeanSparta.Interval.Raw.ub : BitVec n
constructor:
  LeanSparta.Interval.Raw.mk {n : Nat} (lb ub : BitVec n) : LeanSparta.Interval.Raw n
-/
#guard_msgs in
#print LeanSparta.Interval.Raw

/--
info: def LeanSparta.Interval.Raw.bottom : {n : Nat} → LeanSparta.Interval.Raw n :=
fun {n} => { lb := BitVec.intMax n, ub := BitVec.intMin n }
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.bottom

/--
info: def LeanSparta.Interval.Raw.top : {n : Nat} → LeanSparta.Interval.Raw n :=
fun {n} => { lb := BitVec.intMin n, ub := BitVec.intMax n }
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.top

/--
info: def LeanSparta.Interval.Raw.isBottom : {n : Nat} → LeanSparta.Interval.Raw n → Bool :=
fun {n} a => a.ub.slt a.lb
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.isBottom

/--
info: def LeanSparta.Interval.Raw.isTop : {n : Nat} → LeanSparta.Interval.Raw n → Bool :=
fun {n} a => a.lb == BitVec.intMin n && a.ub == BitVec.intMax n
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.isTop

/--
info: def LeanSparta.Interval.Raw.leq : {n : Nat} → LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n → Bool :=
fun {n} a b => a.isBottom || b.lb.sle a.lb && a.ub.sle b.ub
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.leq

/--
info: def LeanSparta.Interval.Raw.equals : {n : Nat} → LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n → Bool :=
fun {n} a b => a.lb == b.lb && a.ub == b.ub
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.equals

/--
info: def LeanSparta.Interval.Raw.WF : {n : Nat} → LeanSparta.Interval.Raw n → Prop :=
fun {n} a => a.lb.sle a.ub = true ∨ a = LeanSparta.Interval.Raw.bottom
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.WF

/--
info: def LeanSparta.Interval.Raw.gamma : {n : Nat} → LeanSparta.Interval.Raw n → Int → Prop :=
fun {n} a x =>
  a.isBottom = false ∧ (a.lb = BitVec.intMin n ∨ a.lb.toInt ≤ x) ∧ (a.ub = BitVec.intMax n ∨ x ≤ a.ub.toInt)
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.gamma

/--
info: @[reducible] def LeanSparta.Interval : (n : Nat) → [NeZero n] → Type :=
fun n [NeZero n] => { a // a.WF }
-/
#guard_msgs in
#print LeanSparta.Interval

/--
info: def LeanSparta.Interval.bottom : {n : Nat} → [inst : NeZero n] → LeanSparta.Interval n :=
fun {n} [NeZero n] => ⟨LeanSparta.Interval.Raw.bottom, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.bottom

/--
info: def LeanSparta.Interval.top : {n : Nat} → [inst : NeZero n] → LeanSparta.Interval n :=
fun {n} [NeZero n] => ⟨LeanSparta.Interval.Raw.top, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.top

/--
info: def LeanSparta.Interval.finite : {n : Nat} →
  [inst : NeZero n] →
    (lb ub : BitVec n) →
      (BitVec.intMin n).slt lb = true ∧ lb.sle ub = true ∧ ub.slt (BitVec.intMax n) = true → LeanSparta.Interval n :=
fun {n} [NeZero n] lb ub h => ⟨{ lb := lb, ub := ub }, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.finite

/--
info: def LeanSparta.Interval.boundedBelow : {n : Nat} →
  [inst : NeZero n] → (lb : BitVec n) → (BitVec.intMin n).slt lb = true → LeanSparta.Interval n :=
fun {n} [NeZero n] lb _h => ⟨{ lb := lb, ub := BitVec.intMax n }, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.boundedBelow

/--
info: def LeanSparta.Interval.boundedAbove : {n : Nat} →
  [inst : NeZero n] → (ub : BitVec n) → ub.slt (BitVec.intMax n) = true → LeanSparta.Interval n :=
fun {n} [NeZero n] ub _h => ⟨{ lb := BitVec.intMin n, ub := ub }, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.boundedAbove

/--
info: def LeanSparta.Interval.high : {n : Nat} → [inst : NeZero n] → LeanSparta.Interval n :=
fun {n} [NeZero n] => ⟨{ lb := BitVec.intMax n, ub := BitVec.intMax n }, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.high

/--
info: def LeanSparta.Interval.low : {n : Nat} → [inst : NeZero n] → LeanSparta.Interval n :=
fun {n} [NeZero n] => ⟨{ lb := BitVec.intMin n, ub := BitVec.intMin n }, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.low

/--
info: @[instance_reducible] def LeanSparta.Interval.instInhabited : {n : Nat} →
  [inst : NeZero n] → Inhabited (LeanSparta.Interval n) :=
fun {n} [NeZero n] => { default := LeanSparta.Interval.top }
-/
#guard_msgs in
#print LeanSparta.Interval.instInhabited

/--
info: def LeanSparta.Interval.isBottom : {n : Nat} → [inst : NeZero n] → LeanSparta.Interval n → Bool :=
fun {n} [NeZero n] a => a.val.isBottom
-/
#guard_msgs in
#print LeanSparta.Interval.isBottom

/--
info: def LeanSparta.Interval.isTop : {n : Nat} → [inst : NeZero n] → LeanSparta.Interval n → Bool :=
fun {n} [NeZero n] a => a.val.isTop
-/
#guard_msgs in
#print LeanSparta.Interval.isTop

/--
info: def LeanSparta.Interval.leq : {n : Nat} → [inst : NeZero n] → LeanSparta.Interval n → LeanSparta.Interval n → Bool :=
fun {n} [NeZero n] a b => a.val.leq b.val
-/
#guard_msgs in
#print LeanSparta.Interval.leq

/--
info: def LeanSparta.Interval.equals : {n : Nat} → [inst : NeZero n] → LeanSparta.Interval n → LeanSparta.Interval n → Bool :=
fun {n} [NeZero n] a b => a.val.equals b.val
-/
#guard_msgs in
#print LeanSparta.Interval.equals

/--
info: def LeanSparta.Interval.lowerBound : {n : Nat} →
  [inst : NeZero n] → (a : LeanSparta.Interval n) → a.isBottom = false → BitVec n :=
fun {n} [NeZero n] a _h => a.val.lb
-/
#guard_msgs in
#print LeanSparta.Interval.lowerBound

/--
info: def LeanSparta.Interval.upperBound : {n : Nat} →
  [inst : NeZero n] → (a : LeanSparta.Interval n) → a.isBottom = false → BitVec n :=
fun {n} [NeZero n] a _h => a.val.ub
-/
#guard_msgs in
#print LeanSparta.Interval.upperBound

/--
info: def LeanSparta.Interval.gamma : {n : Nat} → [inst : NeZero n] → LeanSparta.Interval n → Int → Prop :=
fun {n} [NeZero n] a x => a.val.gamma x
-/
#guard_msgs in
#print LeanSparta.Interval.gamma

/--
info: def LeanSparta.Interval.alpha : {n : Nat} → [inst : NeZero n] → (Int → Prop) → LeanSparta.Interval n :=
fun {n} [NeZero n] S => Classical.choose ⋯
-/
#guard_msgs in
#print LeanSparta.Interval.alpha

/--
info: def LeanSparta.Interval.clampedAdd : {n : Nat} → BitVec n → BitVec n → BitVec n :=
fun {n} a b =>
  if ((0#n).slt a && (BitVec.intMax n - a).slt b) = true then BitVec.intMax n
  else if (a.slt 0#n && b.slt (BitVec.intMin n - a)) = true then BitVec.intMin n else a + b
-/
#guard_msgs in
#print LeanSparta.Interval.clampedAdd

/--
info: def LeanSparta.Interval.Raw.add : {n : Nat} →
  LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n :=
fun {n} a b =>
  if b.isBottom = true then LeanSparta.Interval.Raw.bottom
  else
    if a.isBottom = true then a
    else
      {
        lb :=
          if a.lb = BitVec.intMin n ∨ b.lb = BitVec.intMin n then BitVec.intMin n
          else LeanSparta.Interval.clampedAdd a.lb b.lb,
        ub :=
          if a.ub = BitVec.intMax n ∨ b.ub = BitVec.intMax n then BitVec.intMax n
          else LeanSparta.Interval.clampedAdd a.ub b.ub }
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.add

/--
info: def LeanSparta.Interval.add : {n : Nat} →
  [inst : NeZero n] → LeanSparta.Interval n → LeanSparta.Interval n → LeanSparta.Interval n :=
fun {n} [NeZero n] a b => ⟨a.val.add b.val, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.add

/--
info: def LeanSparta.Interval.addNum : {n : Nat} →
  [inst : NeZero n] → LeanSparta.Interval n → BitVec n → LeanSparta.Interval n :=
fun {n} [NeZero n] a k => a.add ⟨{ lb := k, ub := k }, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.addNum

/--
info: def LeanSparta.Interval.smin : {n : Nat} → BitVec n → BitVec n → BitVec n :=
fun {n} a b => if b.slt a = true then b else a
-/
#guard_msgs in
#print LeanSparta.Interval.smin

/--
info: def LeanSparta.Interval.smax : {n : Nat} → BitVec n → BitVec n → BitVec n :=
fun {n} a b => if a.slt b = true then b else a
-/
#guard_msgs in
#print LeanSparta.Interval.smax

/--
info: def LeanSparta.Interval.Raw.normalize : {n : Nat} → LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n :=
fun {n} r => if r.isBottom = true then LeanSparta.Interval.Raw.bottom else r
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.normalize

/--
info: def LeanSparta.Interval.Raw.join : {n : Nat} →
  LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n :=
fun {n} a b => { lb := LeanSparta.Interval.smin a.lb b.lb, ub := LeanSparta.Interval.smax a.ub b.ub }
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.join

/--
info: def LeanSparta.Interval.Raw.meet : {n : Nat} →
  LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n :=
fun {n} a b => { lb := LeanSparta.Interval.smax a.lb b.lb, ub := LeanSparta.Interval.smin a.ub b.ub }.normalize
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.meet

/--
info: def LeanSparta.Interval.Raw.widen : {n : Nat} →
  LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n :=
fun {n} a b =>
  if a.isBottom = true then b
  else
    { lb := if b.lb.slt a.lb = true then BitVec.intMin n else a.lb,
      ub := if a.ub.slt b.ub = true then BitVec.intMax n else a.ub }
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.widen

/--
info: def LeanSparta.Interval.Raw.narrow : {n : Nat} →
  LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n → LeanSparta.Interval.Raw n :=
fun {n} a b =>
  if b.isBottom = true then LeanSparta.Interval.Raw.bottom
  else
    { lb := if a.lb = BitVec.intMin n then b.lb else a.lb,
        ub := if a.ub = BitVec.intMax n then b.ub else a.ub }.normalize
-/
#guard_msgs in
#print LeanSparta.Interval.Raw.narrow

/--
info: def LeanSparta.Interval.join : {n : Nat} →
  [inst : NeZero n] → LeanSparta.Interval n → LeanSparta.Interval n → LeanSparta.Interval n :=
fun {n} [NeZero n] a b => ⟨a.val.join b.val, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.join

/--
info: def LeanSparta.Interval.meet : {n : Nat} →
  [inst : NeZero n] → LeanSparta.Interval n → LeanSparta.Interval n → LeanSparta.Interval n :=
fun {n} [NeZero n] a b => ⟨a.val.meet b.val, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.meet

/--
info: def LeanSparta.Interval.widen : {n : Nat} →
  [inst : NeZero n] → LeanSparta.Interval n → LeanSparta.Interval n → LeanSparta.Interval n :=
fun {n} [NeZero n] a b => ⟨a.val.widen b.val, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.widen

/--
info: def LeanSparta.Interval.narrow : {n : Nat} →
  [inst : NeZero n] → LeanSparta.Interval n → LeanSparta.Interval n → LeanSparta.Interval n :=
fun {n} [NeZero n] a b => ⟨a.val.narrow b.val, ⋯⟩
-/
#guard_msgs in
#print LeanSparta.Interval.narrow

/--
info: def LeanSparta.Interval.rank : {n : Nat} → [inst : NeZero n] → LeanSparta.Interval n → Nat :=
fun {n} [NeZero n] a =>
  if a.isBottom = true then 3
  else (if a.val.lb = BitVec.intMin n then 0 else 1) + if a.val.ub = BitVec.intMax n then 0 else 1
-/
#guard_msgs in
#print LeanSparta.Interval.rank

/-! ## The key and value types the compiled operations accept

`RuntimeFaithful` and its closed list `Faithful`. -/

/--
info: class LeanSparta.Tree.RuntimeFaithful (β : Type) : Prop
number of parameters: 1
fields:
  LeanSparta.Tree.RuntimeFaithful.faithful : LeanSparta.Tree.Faithful β
constructor:
  LeanSparta.Tree.RuntimeFaithful.mk {β : Type} (faithful : LeanSparta.Tree.Faithful β) :
    LeanSparta.Tree.RuntimeFaithful β
-/
#guard_msgs in
#print LeanSparta.Tree.RuntimeFaithful

/--
info: inductive LeanSparta.Tree.Faithful : Type → Prop
number of parameters: 0
constructors:
LeanSparta.Tree.Faithful.uint8 : LeanSparta.Tree.Faithful UInt8
LeanSparta.Tree.Faithful.uint16 : LeanSparta.Tree.Faithful UInt16
LeanSparta.Tree.Faithful.uint32 : LeanSparta.Tree.Faithful UInt32
LeanSparta.Tree.Faithful.uint64 : LeanSparta.Tree.Faithful UInt64
LeanSparta.Tree.Faithful.nat : LeanSparta.Tree.Faithful Nat
LeanSparta.Tree.Faithful.bool : LeanSparta.Tree.Faithful Bool
LeanSparta.Tree.Faithful.unit : LeanSparta.Tree.Faithful Unit
-/
#guard_msgs in
#print LeanSparta.Tree.Faithful

/-! ## Code that runs other than its definition

`@[implemented_by]` makes compiled code run another definition than the one
the proofs see, so the theorems say nothing about that code unless a
theorem relates the two. This lists every such declaration in LeanSparta
with its implementation and that implementation's body. Each body must be
the shortcut operation (`*S`) applied to Lean's address comparison `ptrEq`
and to the implementation's own parameters, in order (`runsShortcut`); the
shortcut theorems (`*S_eq`) cover that code for every sound `same`. A new or
redirected one, or a changed body, fails the build here.

Both sides of each pair must also take `RuntimeFaithful` instances for the
key and the value type (`requiresRuntimeFaithful`). That check belongs
here, on the definitions themselves: the `*P_eq` theorems get those
instances from their section variables, so their statements keep naming
`RuntimeFaithful` even when a definition drops its own. -/

/-- The shortcut operation `*S` that the compiled operation `*P` runs. -/
def shortcutOf : Name → Name
  | .str p s => .str p (String.ofList s.toList.dropLast ++ "S")
  | n => n

/-- The number of implicit and instance parameters before the first
explicit one in the type `type`. -/
def implicitPrefix : Expr → Nat
  | .forallE _ _ body binderInfo => if binderInfo.isExplicit then 0 else implicitPrefix body + 1
  | _ => 0

/-- Whether `body`, the body of an implementation with parameters `xs`, is
`op` applied to implicit or instance parameters of the implementation (the
key and value types first), then to `ptrEq` on trees, then to each of the
implementation's explicit parameters that is not a proof, in order. -/
def runsShortcut (op : Name) (xs : Array Expr) (body : Expr) : MetaM Bool := do
  let some opInfo := (← getEnv).find? op | return false
  unless body.getAppFn.isConstOf op && xs.size ≥ 2 do
    return false
  let args := body.getAppArgs
  let n := implicitPrefix opInfo.type
  let mut data := #[]
  for x in xs do
    if (← x.fvarId!.getBinderInfo).isExplicit && !(← Meta.isProof x) then
      data := data.push x
  let mut implicitArgs := true
  for a in args.extract 0 n do
    match a with
    | .fvar id =>
      if !xs.contains a || (← id.getBinderInfo).isExplicit then
        implicitArgs := false
    | _ => implicitArgs := false
  let tree := mkApp2 (mkConst ``LeanSparta.Tree) xs[0]! xs[1]!
  return implicitArgs && args[0]? == xs[0]? && args[1]? == xs[1]? &&
    args[n]? == some (mkApp (mkConst ``ptrEq [Level.zero]) tree) &&
    args.extract (n + 1) == data

/-- Whether a declaration takes `RuntimeFaithful` instances for its first two
parameters. In a compiled pair those are the key and value types:
`runsShortcut` checks the implementation's first two parameters against the
tree it compares, and `@[implemented_by]` requires the two sides to have the
same type. -/
def requiresRuntimeFaithful (type : Expr) : MetaM Bool := do
  Meta.forallTelescope type fun xs _ => do
    unless xs.size ≥ 2 do
      return false
    let mut key := false
    let mut value := false
    for x in xs do
      if (← x.fvarId!.getBinderInfo) == .instImplicit then
        let binderType ← Meta.inferType x
        if binderType == mkApp (mkConst ``LeanSparta.Tree.RuntimeFaithful) xs[0]! then
          key := true
        if binderType == mkApp (mkConst ``LeanSparta.Tree.RuntimeFaithful) xs[1]! then
          value := true
    return key && value

/--
info: LeanSparta.Tree.alterP runs LeanSparta.Tree.alterImpl: LeanSparta.Tree.alterS ptrEq veq g k t
LeanSparta.Tree.diffP runs LeanSparta.Tree.diffImpl: LeanSparta.Tree.diffS ptrEq veq f s t
LeanSparta.Tree.equalP runs LeanSparta.Tree.equalImpl: LeanSparta.Tree.equalS ptrEq eq s t
LeanSparta.Tree.interP runs LeanSparta.Tree.interImpl: LeanSparta.Tree.interS ptrEq veq f s t
LeanSparta.Tree.leqP runs LeanSparta.Tree.leqImpl: LeanSparta.Tree.leqS ptrEq le kind s t
LeanSparta.Tree.transformP runs LeanSparta.Tree.transformImpl: LeanSparta.Tree.transformS ptrEq veq g t
LeanSparta.Tree.unionP runs LeanSparta.Tree.unionImpl: LeanSparta.Tree.unionS ptrEq veq f s t
-/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let mut lines : Array String := #[]
  for (name, _) in env.constants.toList do
    let some mod := env.getModuleIdxFor? name | continue
    unless (`LeanSparta).isPrefixOf env.header.moduleNames[mod.toNat]! do continue
    if let some impl := Lean.Compiler.implementedByAttr.getParam? env name then
      let some declInfo := env.find? name | throwError "{name} is missing"
      let some (.defnInfo implInfo) := env.find? impl | throwError "{impl} is not a definition"
      for (decl, type) in [(name, declInfo.type), (impl, implInfo.type)] do
        unless ← liftTermElabM <| requiresRuntimeFaithful type do
          throwError "{decl} does not require RuntimeFaithful keys and values"
      let (runs, body) ← liftTermElabM <| Meta.lambdaTelescope implInfo.value fun xs body =>
        return (← runsShortcut (shortcutOf name) xs body, ← Meta.ppExpr body)
      unless runs do
        throwError "{impl} is not {shortcutOf name} applied to ptrEq and its own parameters"
      let userName := fun (n : Name) => (privateToUserName? n).getD n
      lines := lines.push s!"{userName name} runs {userName impl}: {body}"
  logInfo (String.intercalate "\n" (lines.qsort (· < ·)).toList)

/-! ## Every declaration -/

/-- The declarations whose compiled code runs another definition
(`@[implemented_by]`): each with the module of that definition and its name.
The definition must be private to that module, and these are the only
`unsafe` declarations allowed. A private name is unique only within its
module, so the module is part of the entry. The private names take one
backtick: two would resolve them, and a private name does not resolve
outside its module. -/
def compiledCode : List (Name × Name × Name) := [
  (``LeanSparta.Tree.alterP, `LeanSparta.Tree.Shared, `LeanSparta.Tree.alterImpl),
  (``LeanSparta.Tree.unionP, `LeanSparta.Tree.Shared, `LeanSparta.Tree.unionImpl),
  (``LeanSparta.Tree.interP, `LeanSparta.Tree.Shared, `LeanSparta.Tree.interImpl),
  (``LeanSparta.Tree.diffP, `LeanSparta.Tree.Shared, `LeanSparta.Tree.diffImpl),
  (``LeanSparta.Tree.leqP, `LeanSparta.Tree.Shared, `LeanSparta.Tree.leqImpl),
  (``LeanSparta.Tree.equalP, `LeanSparta.Tree.Shared, `LeanSparta.Tree.equalImpl),
  (``LeanSparta.Tree.transformP, `LeanSparta.Tree.Shared, `LeanSparta.Tree.transformImpl)]

/-- Whether `name` is the private declaration `user` of the module `module`. -/
def isPrivateIn (env : Environment) (name module user : Name) : Bool :=
  isPrivateName name && privateToUserName? name == some user &&
    (env.getModuleIdxFor? name).any (env.header.moduleNames[·.toNat]! == module)

run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    let some module := env.getModuleIdxFor? name | continue
    unless (`LeanSparta).isPrefixOf env.header.moduleNames[module.toNat]! do continue
    if info.isAxiom then
      throwError "{name} is an axiom; prove the claim instead"
    for axiomName in ← collectAxioms name do
      unless standard.contains axiomName do
        throwError "{name} uses the axiom {axiomName}"
    if info matches .opaqueInfo _ then
      throwError "{name} is opaque (`opaque` or `partial def`), so no theorem can unfold it"
    if isExtern env name then
      throwError "{name} has @[extern], so it runs code the theorems do not describe"
    if Compiler.hasCSimpAttribute env name then
      throwError "{name} has @[csimp], so compiled code runs another definition"
    if info.isUnsafe &&
        !compiledCode.any fun (_, implModule, impl) => isPrivateIn env name implModule impl then
      throwError "{name} is unsafe, so the kernel never checks it, and compiledCode does not list it"
    if let some impl := Compiler.implementedByAttr.getParam? env name then
      unless compiledCode.any fun (decl, implModule, implName) =>
          decl == name && isPrivateIn env impl implModule implName do
        throwError "{name} runs {impl}, and compiledCode does not list the pair"
    if info.isTheorem then
      theorems := theorems + 1
  if theorems == 0 then
    throwError "no LeanSparta theorems found"

/-! ## Every declaration, checked again by the kernel

A module compiled with `debug.skipKernelTC` stores declarations the kernel
never checked. This adds every declaration of every LeanSparta module again,
in Lean's kernel, to the modules LeanSparta imports from outside itself, as
`lean4checker` does. It also fails when a LeanSparta module uses the module
system, whose compiled modules need not carry their private declarations. -/

run_cmd do
  let env ← getEnv
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut outside : Array Import := #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless (`LeanSparta).isPrefixOf module do continue
    if data.isModule then
      throwError "{module} uses the module system"
    for info in data.constants do
      constants := constants.insert info.name info
    for imported in data.imports do
      unless (`LeanSparta).isPrefixOf imported.module || outside.contains imported do
        outside := outside.push imported
  if constants.isEmpty then
    throwError "no LeanSparta declarations found"
  let base ← importModules outside {}
  discard <| base.toKernelEnv.replay constants

/-- Type checks `find?_union`'s statement under a new name with the proof
`proofOf` names, in Lean's kernel. -/
def kernelAccepts (newName proofOf : Name) : CommandElabM Bool := do
  let env ← getEnv
  let some (.thmInfo union) := env.find? ``LeanSparta.Tree.find?_union
    | throwError "find?_union is missing"
  let some (.thmInfo other) := env.find? proofOf
    | throwError "{proofOf} is missing"
  let decl := Declaration.thmDecl
    { union with name := newName, all := [newName], value := other.value }
  match env.addDeclCore 0 0 decl none with
  | .ok _ => pure true
  | .error _ => pure false

/-! ## A corrupted proof -/

/-- info: the kernel accepts the real proof and rejects the corrupted one -/
#guard_msgs in
run_cmd do
  let real ← kernelAccepts `LeanSparta.Audit.real ``LeanSparta.Tree.find?_union
  let corrupted ← kernelAccepts `LeanSparta.Audit.corrupted ``LeanSparta.Tree.find?_inter
  unless real do throwError "the kernel rejected the real proof"
  if corrupted then throwError "the kernel accepted a corrupted proof"
  logInfo "the kernel accepts the real proof and rejects the corrupted one"

/-! ## Every module -/

/-- The LeanSparta modules this file imports, all of whose declarations the
check above sees. -/
elab "audited_modules%" : term => do
  let modules := (← getEnv).header.moduleNames.toList.filter (`LeanSparta).isPrefixOf
  return toExpr (modules.map toString)

def auditedModules : List String := audited_modules%

/-- Fails when a module of `:LeanSparta`, which its `[modules]` file lists
one per line, is not among the modules this file imports: `LeanSparta.lean`
must import every module. -/
def main (args : List String) : IO UInt32 := do
  let [listing] := args
    | IO.eprintln "usage: audit <the [modules] file of :LeanSparta>"
      return 2
  let modules := (← IO.FS.readFile listing).splitOn "\n" |>.filter (· != "")
  let missing := modules.filter (!auditedModules.contains ·)
  unless missing.isEmpty do
    IO.eprintln s!"LeanSparta.lean does not import {missing}, so the audit does not see their declarations"
    return 1
  return 0
