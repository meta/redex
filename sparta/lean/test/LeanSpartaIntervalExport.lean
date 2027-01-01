/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import LeanSparta.Interval.Add
import LeanSparta.Interval.Lattice

/-!
# C interface for the interval differential test

`test/IntervalDifferentialTest.cpp` builds the same intervals with Sparta's
`IntervalDomain<Num>` and with LeanSparta's `Interval`, runs the same
operations on both, and compares the results. The functions here run the
`Interval` operations for `Num` of 8, 32 and 64 bits (`lspi8_*`, `lspi32_*`,
`lspi64_*`). A bound crosses the interface as the unsigned integer of the
same width with the same bits (`UInt8`, `UInt32`, `UInt64`), which the C++
casts to and from the signed `Num`, and a yes-or-no answer as `1` or `0`.
This file is only for the test: it is not part of the `LeanSparta` library.

An interval is built with the constructor numbered `kind`: 0
`finite(lb, ub)`, 1 `bounded_below(lb)`, 2 `bounded_above(ub)`, 3 `top()`,
4 `bottom()`, 5 `high()`, 6 `low()`, 7 the default constructor. The test's
`Kind` uses the same numbers; the two must change together. Arguments a
constructor does not take are ignored. The C++ checks the arguments of
`finite`, `bounded_below` and `bounded_above` at runtime; here those checks
are proofs. `accepts` says whether the proofs exist; the test builds only
calls it accepts and checks that the C++ rejects the others, and `make`
panics on a call it does not accept.

`lower` and `upper` return the stored fields, `{MAX, MIN}` for bottom too.
They are not the C++ `lower_bound()` and `upper_bound()`, which refuse
bottom: the test needs the stored fields to check that both sides store
bottom the same way.
-/

namespace LeanSparta.IntervalExport

open BitVec LeanSparta.Interval

/-- Whether the proof arguments of the constructor `kind` exist for `lb` and
`ub`: the C++ runtime checks of `finite`, `bounded_below` and
`bounded_above`. -/
private def accepts {n : Nat} (kind : UInt8) (lb ub : BitVec n) : Bool :=
  match kind with
  | 0 => (intMin n).slt lb && lb.sle ub && ub.slt (intMax n)
  | 1 => (intMin n).slt lb
  | 2 => ub.slt (intMax n)
  | 3 | 4 | 5 | 6 | 7 => true
  | _ => false

/-- The interval the constructor `kind` builds. -/
private def make {n : Nat} [NeZero n] (kind : UInt8) (lb ub : BitVec n) : Interval n :=
  match kind with
  | 0 =>
    if h : (intMin n).slt lb = true ∧ lb.sle ub = true ∧ ub.slt (intMax n) = true then
      finite lb ub h
    else panic! "finite: the C++ rejects these bounds"
  | 1 => if h : (intMin n).slt lb = true then boundedBelow lb h else panic! "bounded_below: lb is MIN"
  | 2 => if h : ub.slt (intMax n) = true then boundedAbove ub h else panic! "bounded_above: ub is MAX"
  | 3 => top
  | 4 => bottom
  | 5 => high
  | 6 => low
  | 7 => default
  | _ => panic! "no constructor with this kind"

private def flag (b : Bool) : UInt8 := if b then 1 else 0

/-! ## 8-bit bounds -/

@[export lspi8_make] def make8 (kind : UInt8) (lb ub : UInt8) : Interval 8 :=
  make kind lb.toBitVec ub.toBitVec
@[export lspi8_accepts] def accepts8 (kind : UInt8) (lb ub : UInt8) : UInt8 :=
  flag (accepts kind lb.toBitVec ub.toBitVec)
@[export lspi8_add] def add8 (a b : Interval 8) : Interval 8 := add a b
@[export lspi8_add_num] def addNum8 (a : Interval 8) (k : UInt8) : Interval 8 := addNum a k.toBitVec
@[export lspi8_join] def join8 (a b : Interval 8) : Interval 8 := join a b
@[export lspi8_meet] def meet8 (a b : Interval 8) : Interval 8 := meet a b
@[export lspi8_widen] def widen8 (a b : Interval 8) : Interval 8 := widen a b
@[export lspi8_narrow] def narrow8 (a b : Interval 8) : Interval 8 := narrow a b
@[export lspi8_is_bottom] def isBottom8 (a : Interval 8) : UInt8 := flag a.isBottom
@[export lspi8_is_top] def isTop8 (a : Interval 8) : UInt8 := flag a.isTop
@[export lspi8_leq] def leq8 (a b : Interval 8) : UInt8 := flag (leq a b)
@[export lspi8_equals] def equals8 (a b : Interval 8) : UInt8 := flag (equals a b)
@[export lspi8_lower] def lower8 (a : Interval 8) : UInt8 := UInt8.ofBitVec a.val.lb
@[export lspi8_upper] def upper8 (a : Interval 8) : UInt8 := UInt8.ofBitVec a.val.ub

/-! ## 32-bit bounds -/

@[export lspi32_make] def make32 (kind : UInt8) (lb ub : UInt32) : Interval 32 :=
  make kind lb.toBitVec ub.toBitVec
@[export lspi32_accepts] def accepts32 (kind : UInt8) (lb ub : UInt32) : UInt8 :=
  flag (accepts kind lb.toBitVec ub.toBitVec)
@[export lspi32_add] def add32 (a b : Interval 32) : Interval 32 := add a b
@[export lspi32_add_num] def addNum32 (a : Interval 32) (k : UInt32) : Interval 32 := addNum a k.toBitVec
@[export lspi32_join] def join32 (a b : Interval 32) : Interval 32 := join a b
@[export lspi32_meet] def meet32 (a b : Interval 32) : Interval 32 := meet a b
@[export lspi32_widen] def widen32 (a b : Interval 32) : Interval 32 := widen a b
@[export lspi32_narrow] def narrow32 (a b : Interval 32) : Interval 32 := narrow a b
@[export lspi32_is_bottom] def isBottom32 (a : Interval 32) : UInt8 := flag a.isBottom
@[export lspi32_is_top] def isTop32 (a : Interval 32) : UInt8 := flag a.isTop
@[export lspi32_leq] def leq32 (a b : Interval 32) : UInt8 := flag (leq a b)
@[export lspi32_equals] def equals32 (a b : Interval 32) : UInt8 := flag (equals a b)
@[export lspi32_lower] def lower32 (a : Interval 32) : UInt32 := UInt32.ofBitVec a.val.lb
@[export lspi32_upper] def upper32 (a : Interval 32) : UInt32 := UInt32.ofBitVec a.val.ub

/-! ## 64-bit bounds -/

@[export lspi64_make] def make64 (kind : UInt8) (lb ub : UInt64) : Interval 64 :=
  make kind lb.toBitVec ub.toBitVec
@[export lspi64_accepts] def accepts64 (kind : UInt8) (lb ub : UInt64) : UInt8 :=
  flag (accepts kind lb.toBitVec ub.toBitVec)
@[export lspi64_add] def add64 (a b : Interval 64) : Interval 64 := add a b
@[export lspi64_add_num] def addNum64 (a : Interval 64) (k : UInt64) : Interval 64 := addNum a k.toBitVec
@[export lspi64_join] def join64 (a b : Interval 64) : Interval 64 := join a b
@[export lspi64_meet] def meet64 (a b : Interval 64) : Interval 64 := meet a b
@[export lspi64_widen] def widen64 (a b : Interval 64) : Interval 64 := widen a b
@[export lspi64_narrow] def narrow64 (a b : Interval 64) : Interval 64 := narrow a b
@[export lspi64_is_bottom] def isBottom64 (a : Interval 64) : UInt8 := flag a.isBottom
@[export lspi64_is_top] def isTop64 (a : Interval 64) : UInt8 := flag a.isTop
@[export lspi64_leq] def leq64 (a b : Interval 64) : UInt8 := flag (leq a b)
@[export lspi64_equals] def equals64 (a b : Interval 64) : UInt8 := flag (equals a b)
@[export lspi64_lower] def lower64 (a : Interval 64) : UInt64 := UInt64.ofBitVec a.val.lb
@[export lspi64_upper] def upper64 (a : Interval 64) : UInt64 := UInt64.ofBitVec a.val.ub

end LeanSparta.IntervalExport
