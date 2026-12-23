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
   `find?` and the others), and the key instances, so a changed definition
   cannot change what a pinned statement means unnoticed;
3. every declaration of every LeanSparta module, private ones and the ones
   Lean generates included: none is an axiom; each rests only on Lean's
   standard axioms `propext`, `Classical.choice` and `Quot.sound`, so no
   `sorry` (`sorryAx`) and no native-code axiom (`Lean.ofReduceBool`,
   `bv_decide`'s) is behind any of them; none is `opaque`, `@[extern]` or
   `@[csimp]`; and none is `unsafe` or `@[implemented_by]` unless
   `compiledCode` lists it;
4. that Lean's kernel accepts every declaration of every LeanSparta module
   when they are added again, so none was stored without its check (as
   `debug.skipKernelTC` allows), and that no LeanSparta module uses the
   module system;
5. that Lean's kernel rejects a corrupted proof: the proof of
   `find?_inter` offered for the statement of `find?_union`. The same check
   with `find?_union`'s own proof must pass, so the rejection comes from the
   proof, not from how the check is set up.

Running it (`buck2 test fbsource//xplat/sparta/lean:audit`) also checks that
every module of `:LeanSparta` is among the modules this file imports, so
that checks 3 and 4 see every declaration.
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

/-! ## Every declaration -/

/-- The declarations whose compiled code runs another definition
(`@[implemented_by]`): each with the module of that definition and its name.
The definition must be private to that module, and these are the only
`unsafe` declarations allowed. A private name is unique only within its
module, so the module is part of the entry. -/
def compiledCode : List (Name × Name × Name) := []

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
