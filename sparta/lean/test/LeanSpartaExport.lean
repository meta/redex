/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Map
import LeanSparta.Set

/-!
# C interface for the differential test

`test/DifferentialTest.cpp` runs the same random operations on Sparta's
C++ maps and sets, on LeanSparta's `Map` and `Set` and on a plain model,
and compares the three. The functions here run the `Map` and `Set`
operations, compiled to the operations their theorems are about, with
32-bit (`lsp32_*`) or 64-bit (`lsp64_*`) keys and 32-bit values. The
reference maps and sets the test compares against are built with
`refInsert` and `setRefInsert`, plain `Tree.alter`. This file is only for
the test: it is not part of the `LeanSparta` library.

`d` is the default value of a map (0 when the default is the bottom,
`0xFFFFFFFF` when it is the top); a result equal to `d` drops the key, as
Sparta does. `fid`, `gid` and `pid` name a combining function, an update
function and a filter predicate from the lists below, which the C++ test
repeats. Each combining operation takes the conditions of
`LeanSparta.Contracts` its function must meet as proof arguments, so
`unionFn?`, `interFn?` and `diffFn?` give each function with its proofs,
for the defaults the test passes it with, and nothing for any other id.
-/

namespace LeanSparta.Export

/-- `r` when `l` is the default `d`, `l` when `r` is, else `both`: a
combining function with `d` as its identity on both sides. -/
def unlessDefault (d l r both : UInt32) : UInt32 :=
  if l == d then r else if r == d then l else both

/-- The left value unless it is `d`: depends on the order of its arguments. -/
def leftUnless (d l r : UInt32) : UInt32 := if l != d then l else r

/-- The value both agree on, else `d`: returns the default for two other
values. -/
def agree (d l r : UInt32) : UInt32 := unlessDefault d l r (if l == r then l else d)

/-- The left value if it is not larger, else `d`: both of the above. -/
def leftIfLe (d l r : UInt32) : UInt32 := unlessDefault d l r (if l ≤ r then l else d)

/-- The bits of `l` that `r` does not set. -/
def andNot (l r : UInt32) : UInt32 := l &&& ~~~r

/-- The left value if it is larger, else 0. -/
def leftIfGt (l r : UInt32) : UInt32 := if l > r then l else 0

/-- The bits of `l` and the bits `r` does not set. -/
def orNot (l r : UInt32) : UInt32 := l ||| ~~~r

/-- The combining functions of the test, by id. -/
def combine (fid : UInt8) : UInt32 → UInt32 → UInt32 :=
  match fid with
  | 0 => leftUnless 0
  | 1 => agree 0
  | 2 => leftIfLe 0
  | 3 => (· ||| ·)
  | 4 => (· &&& ·)
  | 5 => andNot
  | 6 => leftIfGt
  | 7 => orNot
  | 8 => leftUnless 0xFFFFFFFF
  | 9 => agree 0xFFFFFFFF
  | 10 => leftIfLe 0xFFFFFFFF
  | _ => panic! "unknown function id"

/-- The update functions of the test, by id. -/
def updateFn (gid : UInt8) (v : UInt32) : UInt32 :=
  match gid with
  | 0 => v + 1
  | 1 => 0
  | 2 => v * 2
  | 3 => v ^^^ 1
  | _ => panic! "unknown function id"

/-- The filter predicates of the test, by id, on the key widened to 64
bits and the value. Sets pass the value 0, so predicate 1 keeps every
element there: the filter that changes nothing. -/
def keepFn (pid : UInt8) (k : UInt64) (v : UInt32) : Bool :=
  match pid with
  | 0 => k % 2 == 1
  | 1 => v % 2 == 0
  | 2 => (k.toUInt32 ^^^ v) % 3 != 0
  | _ => panic! "unknown function id"

/-! ## The conditions the combining functions meet -/

private theorem unlessDefault_identity (d : UInt32) (both : UInt32 → UInt32 → UInt32) :
    DefaultIsIdentity d (fun l r => unlessDefault d l r (both l r)) := fun x => by
  by_cases h : x = d <;> simp [unlessDefault, h]

private theorem allOnes_eq : (0xFFFFFFFF : UInt32) = -1 := by decide

theorem leftUnless_idempotent (d : UInt32) : Idempotent (leftUnless d) := fun x => by
  simp [leftUnless]

theorem leftUnless_identity (d : UInt32) : DefaultIsIdentity d (leftUnless d) := fun x => by
  by_cases h : x = d <;> simp [leftUnless, h]

theorem agree_idempotent (d : UInt32) : Idempotent (agree d) := fun x => by
  simp [agree, unlessDefault]

theorem agree_identity (d : UInt32) : DefaultIsIdentity d (agree d) :=
  unlessDefault_identity d _

theorem leftIfLe_idempotent (d : UInt32) : Idempotent (leftIfLe d) := fun x => by
  simp [leftIfLe, unlessDefault]

theorem leftIfLe_identity (d : UInt32) : DefaultIsIdentity d (leftIfLe d) :=
  unlessDefault_identity d _

theorem or_idempotent : Idempotent (α := UInt32) (· ||| ·) := fun _ => UInt32.or_self

theorem or_identity : DefaultIsIdentity (0 : UInt32) (· ||| ·) := fun _ =>
  ⟨UInt32.zero_or, UInt32.or_zero⟩

theorem and_idempotent : Idempotent (α := UInt32) (· &&& ·) := fun _ => UInt32.and_self

theorem and_identity : DefaultIsIdentity (0xFFFFFFFF : UInt32) (· &&& ·) := fun _ => by
  rw [allOnes_eq]
  exact ⟨UInt32.neg_one_and, UInt32.and_neg_one⟩

theorem andNot_selfDiff : SelfDiffIsDefault 0 andNot := fun _ => UInt32.and_not_self

theorem andNot_absorbs : DefaultAbsorbs 0 andNot := fun _ => UInt32.zero_and

theorem leftIfGt_selfDiff : SelfDiffIsDefault 0 leftIfGt := fun x => by
  simp [leftIfGt, UInt32.lt_irrefl]

theorem leftIfGt_absorbs : DefaultAbsorbs 0 leftIfGt := fun x => by
  simp [leftIfGt]

theorem orNot_selfDiff : SelfDiffIsDefault 0xFFFFFFFF orNot := fun _ => by
  rw [allOnes_eq]
  exact UInt32.or_not_self

theorem orNot_absorbs : DefaultAbsorbs 0xFFFFFFFF orNot := fun _ => by
  rw [allOnes_eq]
  exact UInt32.neg_one_or

/-- `combine fid` with the conditions `Map.unionWith` takes for the default
`d`, for the ids the test passes to union with that default. -/
def unionFn? (d : UInt32) (fid : UInt8) :
    Option {f : UInt32 → UInt32 → UInt32 // Idempotent f ∧ DefaultIsIdentity d f} :=
  match d, fid with
  | 0, 0 => some ⟨combine 0, leftUnless_idempotent _, leftUnless_identity _⟩
  | 0, 1 => some ⟨combine 1, agree_idempotent _, agree_identity _⟩
  | 0, 2 => some ⟨combine 2, leftIfLe_idempotent _, leftIfLe_identity _⟩
  | 0, 3 => some ⟨combine 3, or_idempotent, or_identity⟩
  | 0xFFFFFFFF, 4 => some ⟨combine 4, and_idempotent, and_identity⟩
  | 0xFFFFFFFF, 8 => some ⟨combine 8, leftUnless_idempotent _, leftUnless_identity _⟩
  | 0xFFFFFFFF, 9 => some ⟨combine 9, agree_idempotent _, agree_identity _⟩
  | 0xFFFFFFFF, 10 => some ⟨combine 10, leftIfLe_idempotent _, leftIfLe_identity _⟩
  | _, _ => none

/-- `combine fid` with the condition `Map.intersectionWith` takes, for the
ids the test passes to intersection. That condition does not involve the
default, so neither does this list; the C++ test passes 8 to 10 only with
the top default, as `functions_for_default` there explains. -/
def interFn? (fid : UInt8) : Option {f : UInt32 → UInt32 → UInt32 // Idempotent f} :=
  match fid with
  | 0 => some ⟨combine 0, leftUnless_idempotent _⟩
  | 1 => some ⟨combine 1, agree_idempotent _⟩
  | 2 => some ⟨combine 2, leftIfLe_idempotent _⟩
  | 3 => some ⟨combine 3, or_idempotent⟩
  | 4 => some ⟨combine 4, and_idempotent⟩
  | 8 => some ⟨combine 8, leftUnless_idempotent _⟩
  | 9 => some ⟨combine 9, agree_idempotent _⟩
  | 10 => some ⟨combine 10, leftIfLe_idempotent _⟩
  | _ => none

/-- `combine fid` with the conditions `Map.differenceWith` takes for the
default `d`, for the ids the test passes to difference with that default. -/
def diffFn? (d : UInt32) (fid : UInt8) :
    Option {f : UInt32 → UInt32 → UInt32 // SelfDiffIsDefault d f ∧ DefaultAbsorbs d f} :=
  match d, fid with
  | 0, 5 => some ⟨combine 5, andNot_selfDiff, andNot_absorbs⟩
  | 0, 6 => some ⟨combine 6, leftIfGt_selfDiff, leftIfGt_absorbs⟩
  | 0xFFFFFFFF, 7 => some ⟨combine 7, orNot_selfDiff, orNot_absorbs⟩
  | _, _ => none

/-- The order of the test's maps: the subset order on bit sets. -/
def bitLe (a b : UInt32) : Bool := a &&& ~~~b == 0

theorem bitLe_refl (x : UInt32) : bitLe x x = true := by
  simp [bitLe, UInt32.and_not_self]

theorem bitLe_bottom (x : UInt32) (h : x ≠ 0) : bitLe x 0 = false ∧ bitLe 0 x = true := by
  simp [bitLe, h]

/-- Only all ones has no zero bit: `~~~x = 0` means `x` is all ones. -/
theorem eq_allOnes_of_not_eq_zero {x : UInt32} (hx : ~~~x = 0) : x = -1 := by
  simpa using congrArg (~~~·) hx

theorem bitLe_top (x : UInt32) (h : x ≠ 0xFFFFFFFF) :
    bitLe x 0xFFFFFFFF = true ∧ bitLe 0xFFFFFFFF x = false := by
  rw [allOnes_eq] at h ⊢
  constructor
  · simp [bitLe]
  · have hx : ~~~x ≠ 0 := fun hx => h (eq_allOnes_of_not_eq_zero hx)
    simp [bitLe, hx]

/-- The value interface of the test's maps for the default `d`: the subset
order on bit sets, whose bottom is 0 and whose top is all ones, for the two
defaults the test uses. -/
def bitInterface? (d : UInt32) : Option (ValueInterface UInt32 d) :=
  match d with
  | 0 => some ⟨.bottom, bitLe, bitLe_refl, bitLe_bottom⟩
  | 0xFFFFFFFF => some ⟨.top, bitLe, bitLe_refl, bitLe_top⟩
  | _ => none

/-! ## Maps and sets -/

section Generic

variable {K : Type} [PatriciaKey K]

def insert (d : UInt32) (m : Map K UInt32 d) (k : K) (v : UInt32) : Map K UInt32 d :=
  m.insertOrAssign k v

def remove (d : UInt32) (m : Map K UInt32 d) (k : K) : Map K UInt32 d := m.remove k

def update (d : UInt32) (gid : UInt8) (m : Map K UInt32 d) (k : K) : Map K UInt32 d :=
  m.update (updateFn gid) k

def union (d : UInt32) (fid : UInt8) (m n : Map K UInt32 d) : Map K UInt32 d :=
  match unionFn? d fid with
  | some ⟨f, hf, hid⟩ => m.unionWith f hf hid n
  | none => panic! "no union function with this id for this default"

def inter (d : UInt32) (fid : UInt8) (m n : Map K UInt32 d) : Map K UInt32 d :=
  match interFn? fid with
  | some ⟨f, hf⟩ => m.intersectionWith f hf n
  | none => panic! "no intersection function with this id"

def diff (d : UInt32) (fid : UInt8) (m n : Map K UInt32 d) : Map K UInt32 d :=
  match diffFn? d fid with
  | some ⟨f, hf, hz⟩ => m.differenceWith f hf hz n
  | none => panic! "no difference function with this id for this default"

def get (d : UInt32) (m : Map K UInt32 d) (k : K) : UInt32 := m.get k

/-- `leq` with the subset order on bit sets, under the value interface for
the default `d`. -/
def leq (d : UInt32) (m n : Map K UInt32 d) : UInt8 :=
  match bitInterface? d with
  | some vi => (m.leq vi n).toUInt8
  | none => panic! "no value interface for this default"

def equal (d : UInt32) (m n : Map K UInt32 d) : UInt8 := (m.equals n).toUInt8

def transform (d : UInt32) (gid : UInt8) (m : Map K UInt32 d) : Map K UInt32 d :=
  m.transform (updateFn gid)

/-- The key widened to 64 bits, as the C++ predicates see it. -/
def keyBits (k : K) : UInt64 := (PatriciaKey.toBitVec k).toNat.toUInt64

def filter (d : UInt32) (pid : UInt8) (m : Map K UInt32 d) : Map K UInt32 d :=
  m.filter fun k v => keepFn pid (keyBits k) v

def eraseMatching (d : UInt32) (m : Map K UInt32 d) (keyMask : K) : Map K UInt32 d :=
  m.eraseAllMatching keyMask

/-- The value to store for `v`: none for the default. `keepD` and `keepD_ne`
repeat `Map.keep` and `Map.keep_ne`, which the library keeps private. -/
def keepD (d v : UInt32) : Option UInt32 := if v == d then none else some v

theorem keepD_ne {d v w : UInt32} (h : keepD d v = some w) : w ≠ d := by
  unfold keepD at h
  split at h
  · cases h
  · next hv => cases h; simpa using hv

/-- The reference for the test: insertion with `Tree.alter` alone, so that
the map the test compares against is built the same way whatever operation
is under test. -/
def refInsert (d : UInt32) (m : Map K UInt32 d) (k : K) (v : UInt32) : Map K UInt32 d :=
  have w := Tree.WF_alter (fun _ => keepD d v) k m.wf
  ⟨Tree.alter (fun _ => keepD d v) k m.tree, w, Tree.AllV_of_find w fun k' w h => by
    rw [Tree.find?_alter _ _ m.wf] at h
    split at h
    · exact keepD_ne h
    · exact Map.find?_ne_default h⟩

def pushU32 (b : ByteArray) (x : UInt32) : ByteArray :=
  b.push x.toUInt8 |>.push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8
    |>.push (x >>> 24).toUInt8

def pushU64 (b : ByteArray) (x : UInt64) : ByteArray :=
  pushU32 (pushU32 b x.toUInt32) (x >>> 32).toUInt32

/-- The tree in preorder: tag 0 = empty, 1 = leaf (key, value), 2 = branch
(prefix, bit, left, right); keys widened to 64 bits; little-endian. -/
def treeShape {α : Type} : Tree K α → (α → UInt32) → ByteArray → ByteArray
  | .nil, _, b => b.push 0
  | .leaf k v, val, b => pushU32 (pushU64 (b.push 1) (keyBits k)) (val v)
  | .br p m l r, val, b =>
    treeShape r val (treeShape l val (pushU64 (pushU64 (b.push 2) (keyBits p))
      (keyBits m)))

def shape (d : UInt32) (m : Map K UInt32 d) : ByteArray := treeShape m.tree id ByteArray.empty

def setInsert (s : Set K) (k : K) : Set K := s.insert k
def setRemove (s : Set K) (k : K) : Set K := s.remove k
def setUnion (s t : Set K) : Set K := s.union t
def setInter (s t : Set K) : Set K := s.inter t
def setDiff (s t : Set K) : Set K := s.diff t
def setSubset (s t : Set K) : UInt8 := (s.isSubsetOf t).toUInt8
def setEqual (s t : Set K) : UInt8 := (s.equals t).toUInt8
def setFilter (pid : UInt8) (s : Set K) : Set K :=
  s.filter fun k => keepFn pid (keyBits k) 0
def setContains (s : Set K) (k : K) : UInt8 := (s.contains k).toUInt8
/-- The reference for the test, as `refInsert` for maps. -/
def setRefInsert (s : Set K) (k : K) : Set K :=
  ⟨Tree.alter (fun _ => some ()) k s.tree, Tree.WF_alter _ _ s.wf⟩
def setShape (s : Set K) : ByteArray := treeShape s.tree (fun _ => 0) ByteArray.empty

end Generic

/-! ## 32-bit keys -/

@[export lsp32_empty] def empty32 (d : UInt32) : Map UInt32 UInt32 d :=
  Map.empty
@[export lsp32_insert] def insert32 (d : UInt32) (m : Map UInt32 UInt32 d) (k : UInt32) (v : UInt32) : Map UInt32 UInt32 d :=
  insert d m k v
@[export lsp32_remove] def remove32 (d : UInt32) (m : Map UInt32 UInt32 d) (k : UInt32) : Map UInt32 UInt32 d :=
  remove d m k
@[export lsp32_update] def update32 (d : UInt32) (gid : UInt8) (m : Map UInt32 UInt32 d) (k : UInt32) : Map UInt32 UInt32 d :=
  update d gid m k
@[export lsp32_union] def union32 (d : UInt32) (fid : UInt8) (m n : Map UInt32 UInt32 d) : Map UInt32 UInt32 d :=
  union d fid m n
@[export lsp32_inter] def inter32 (d : UInt32) (fid : UInt8) (m n : Map UInt32 UInt32 d) : Map UInt32 UInt32 d :=
  inter d fid m n
@[export lsp32_diff] def diff32 (d : UInt32) (fid : UInt8) (m n : Map UInt32 UInt32 d) : Map UInt32 UInt32 d :=
  diff d fid m n
@[export lsp32_at] def at32 (d : UInt32) (m : Map UInt32 UInt32 d) (k : UInt32) : UInt32 :=
  get d m k
@[export lsp32_leq] def leq32 (d : UInt32) (m n : Map UInt32 UInt32 d) : UInt8 :=
  leq d m n
@[export lsp32_equal] def equal32 (d : UInt32) (m n : Map UInt32 UInt32 d) : UInt8 :=
  equal d m n
@[export lsp32_transform] def transform32 (d : UInt32) (gid : UInt8) (m : Map UInt32 UInt32 d) : Map UInt32 UInt32 d :=
  transform d gid m
@[export lsp32_filter] def filter32 (d : UInt32) (pid : UInt8) (m : Map UInt32 UInt32 d) : Map UInt32 UInt32 d :=
  filter d pid m
@[export lsp32_erase_matching] def eraseMatching32 (d : UInt32) (m : Map UInt32 UInt32 d) (keyMask : UInt32) : Map UInt32 UInt32 d :=
  eraseMatching d m keyMask
@[export lsp32_ref_insert] def refInsert32 (d : UInt32) (m : Map UInt32 UInt32 d) (k : UInt32) (v : UInt32) : Map UInt32 UInt32 d :=
  refInsert d m k v
@[export lsp32_shape] def shape32 (d : UInt32) (m : Map UInt32 UInt32 d) : ByteArray :=
  shape d m
/-- The argument is unused: an exported definition without parameters
becomes a C variable set at initialization, not a C function. -/
@[export lsp32_set_empty] def setEmpty32 (_ : UInt8) : Set UInt32 :=
  Set.empty
@[export lsp32_set_insert] def setInsert32 (s : Set UInt32) (k : UInt32) : Set UInt32 :=
  setInsert s k
@[export lsp32_set_remove] def setRemove32 (s : Set UInt32) (k : UInt32) : Set UInt32 :=
  setRemove s k
@[export lsp32_set_union] def setUnion32 (s t : Set UInt32) : Set UInt32 :=
  setUnion s t
@[export lsp32_set_inter] def setInter32 (s t : Set UInt32) : Set UInt32 :=
  setInter s t
@[export lsp32_set_diff] def setDiff32 (s t : Set UInt32) : Set UInt32 :=
  setDiff s t
@[export lsp32_set_subset] def setSubset32 (s t : Set UInt32) : UInt8 :=
  setSubset s t
@[export lsp32_set_equal] def setEqual32 (s t : Set UInt32) : UInt8 :=
  setEqual s t
@[export lsp32_set_erase_matching] def setEraseMatching32 (s : Set UInt32) (keyMask : UInt32) : Set UInt32 :=
  s.eraseAllMatching keyMask
@[export lsp32_set_ref_insert] def setRefInsert32 (s : Set UInt32) (k : UInt32) : Set UInt32 :=
  setRefInsert s k
@[export lsp32_set_filter] def setFilter32 (pid : UInt8) (s : Set UInt32) : Set UInt32 :=
  setFilter pid s
@[export lsp32_set_contains] def setContains32 (s : Set UInt32) (k : UInt32) : UInt8 :=
  setContains s k
@[export lsp32_set_shape] def setShape32 (s : Set UInt32) : ByteArray :=
  setShape s

/-! ## 64-bit keys -/

@[export lsp64_empty] def empty64 (d : UInt32) : Map UInt64 UInt32 d :=
  Map.empty
@[export lsp64_insert] def insert64 (d : UInt32) (m : Map UInt64 UInt32 d) (k : UInt64) (v : UInt32) : Map UInt64 UInt32 d :=
  insert d m k v
@[export lsp64_remove] def remove64 (d : UInt32) (m : Map UInt64 UInt32 d) (k : UInt64) : Map UInt64 UInt32 d :=
  remove d m k
@[export lsp64_update] def update64 (d : UInt32) (gid : UInt8) (m : Map UInt64 UInt32 d) (k : UInt64) : Map UInt64 UInt32 d :=
  update d gid m k
@[export lsp64_union] def union64 (d : UInt32) (fid : UInt8) (m n : Map UInt64 UInt32 d) : Map UInt64 UInt32 d :=
  union d fid m n
@[export lsp64_inter] def inter64 (d : UInt32) (fid : UInt8) (m n : Map UInt64 UInt32 d) : Map UInt64 UInt32 d :=
  inter d fid m n
@[export lsp64_diff] def diff64 (d : UInt32) (fid : UInt8) (m n : Map UInt64 UInt32 d) : Map UInt64 UInt32 d :=
  diff d fid m n
@[export lsp64_at] def at64 (d : UInt32) (m : Map UInt64 UInt32 d) (k : UInt64) : UInt32 :=
  get d m k
@[export lsp64_leq] def leq64 (d : UInt32) (m n : Map UInt64 UInt32 d) : UInt8 :=
  leq d m n
@[export lsp64_equal] def equal64 (d : UInt32) (m n : Map UInt64 UInt32 d) : UInt8 :=
  equal d m n
@[export lsp64_transform] def transform64 (d : UInt32) (gid : UInt8) (m : Map UInt64 UInt32 d) : Map UInt64 UInt32 d :=
  transform d gid m
@[export lsp64_filter] def filter64 (d : UInt32) (pid : UInt8) (m : Map UInt64 UInt32 d) : Map UInt64 UInt32 d :=
  filter d pid m
@[export lsp64_erase_matching] def eraseMatching64 (d : UInt32) (m : Map UInt64 UInt32 d) (keyMask : UInt64) : Map UInt64 UInt32 d :=
  eraseMatching d m keyMask
@[export lsp64_ref_insert] def refInsert64 (d : UInt32) (m : Map UInt64 UInt32 d) (k : UInt64) (v : UInt32) : Map UInt64 UInt32 d :=
  refInsert d m k v
@[export lsp64_shape] def shape64 (d : UInt32) (m : Map UInt64 UInt32 d) : ByteArray :=
  shape d m
/-- The argument is unused: an exported definition without parameters
becomes a C variable set at initialization, not a C function. -/
@[export lsp64_set_empty] def setEmpty64 (_ : UInt8) : Set UInt64 :=
  Set.empty
@[export lsp64_set_insert] def setInsert64 (s : Set UInt64) (k : UInt64) : Set UInt64 :=
  setInsert s k
@[export lsp64_set_remove] def setRemove64 (s : Set UInt64) (k : UInt64) : Set UInt64 :=
  setRemove s k
@[export lsp64_set_union] def setUnion64 (s t : Set UInt64) : Set UInt64 :=
  setUnion s t
@[export lsp64_set_inter] def setInter64 (s t : Set UInt64) : Set UInt64 :=
  setInter s t
@[export lsp64_set_diff] def setDiff64 (s t : Set UInt64) : Set UInt64 :=
  setDiff s t
@[export lsp64_set_subset] def setSubset64 (s t : Set UInt64) : UInt8 :=
  setSubset s t
@[export lsp64_set_equal] def setEqual64 (s t : Set UInt64) : UInt8 :=
  setEqual s t
@[export lsp64_set_erase_matching] def setEraseMatching64 (s : Set UInt64) (keyMask : UInt64) : Set UInt64 :=
  s.eraseAllMatching keyMask
@[export lsp64_set_ref_insert] def setRefInsert64 (s : Set UInt64) (k : UInt64) : Set UInt64 :=
  setRefInsert s k
@[export lsp64_set_filter] def setFilter64 (pid : UInt8) (s : Set UInt64) : Set UInt64 :=
  setFilter pid s
@[export lsp64_set_contains] def setContains64 (s : Set UInt64) (k : UInt64) : UInt8 :=
  setContains s k
@[export lsp64_set_shape] def setShape64 (s : Set UInt64) : ByteArray :=
  setShape s

end LeanSparta.Export
