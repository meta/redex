/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import Lean

/-!
# The checks every package's audit runs

A package's audit file checks that the package's theorems mean what they
say and that its compiled code is the code they are about. Most of it is
the package's own: the statements it pins. The checks here are the same for
every package, so every audit runs this code instead of a copy:

- `checkDeclarations pkg` walks every declaration of every module
  whose name starts with `pkg`, private ones and the ones Lean generates
  included. None may be an axiom, and each must rest only on Lean's
  standard axioms `propext`, `Classical.choice` and `Quot.sound`, so no
  `sorry` (`sorryAx`) and no native-code axiom (`Lean.ofReduceBool`,
  `bv_decide`'s) is behind any of them. None may be `opaque` (which
  `partial def` produces), `@[extern]`, `@[csimp]`, `@[init]` (whose
  action replaces the value when the program starts), `@[implemented_by]`
  or `unsafe`, which make a running program use other code or values than
  the definition. None may be `partial` either, except one shaped like the
  copy Lean makes of a recursive definition for its compiler: named
  `<definition>._unsafe_rec`, where `<definition>` is a safe definition of
  the same module with the same type and universe parameters, and referring
  to no `partial` or `unsafe` declaration but itself. Compiled code that
  calls `<definition>` runs that copy, and the walk checks the copy's
  shape, not its body (see `checkUnsafeRec`).
- `replayDeclarations pkg` adds every declaration of those modules again,
  in Lean's kernel, except the `partial` ones, which Lean's replay skips,
  so no other declaration was stored without the kernel's check (as
  `debug.skipKernelTC` allows). It fails when one of the modules uses the
  module system, whose compiled modules need not carry their private
  declarations.
- `audited_modules% pkg` lists the modules starting with `pkg` that the
  audit file imports, and `checkImports`, run as the audit's `main` with
  the library's `[modules]` file, fails when that file lists no module or
  the audit does not import a module of the library, so that the walk sees
  every declaration.

No upstream tool combines these checks for a package that audits itself, so
the pieces correspond to separate ones. The declaration walk is closest to
the community's `axiom-audit`, and the kernel replay to Lean core's
`leanchecker` and `lake check`. Import completeness is what Mathlib's
`mk_all --check` and Cedar's `checkThm` do, while the statement pins in a
package's own audit file play the role of comparator's challenge file. We
run our own because our packages build with Buck rather than Lake, because
none of those tools enforces our declaration-marker rules, and because
import completeness has to be checked against Buck's module list.
-/

namespace AuditChecks

open Lean Elab Command

/-- The imported module that declares `name`, if an imported module does. -/
private def moduleOf? (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?

/-- The imported modules whose names start with `pkg`, with their data. -/
private def packageModules (env : Environment) (pkg : Name) : Array (Name × ModuleData) :=
  (env.header.moduleNames.zip env.header.moduleData).filter (pkg.isPrefixOf ·.1)

/-- The declarations of the imported modules whose names start with `pkg`,
private and generated ones included. -/
def packageConstants (env : Environment) (pkg : Name) : List (Name × ConstantInfo) :=
  env.constants.toList.filter fun (name, _) => (moduleOf? env name).any pkg.isPrefixOf

/-- Lean's standard axioms, the only ones a declaration may rest on. -/
private def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Fails unless `name`, a `partial` definition `d`, has the shape of the copy
Lean makes of a recursive definition for its compiler: it is named
`<base>._unsafe_rec`, `<base>` is a safe definition of the same module with
the same type and universe parameters, and `d` refers to no `partial` or
`unsafe` declaration but itself, and to no declaration missing from the
environment.

Limits: compiled code that calls `<base>` runs `d`, but the check does not
compare `d`'s body with `<base>`'s, and `replayDeclarations` does not check
`d` in the kernel again, because Lean's replay skips `partial` definitions.
Three kinds of recursive declaration that Lean accepts fail the check: a
mutually recursive definition, whose copies refer to each other; a
definition whose type contains a `let`, which Lean stores in the definition
and its copy in two different forms; and a recursive instance of a
proposition, which Lean stores as a theorem. -/
private def checkUnsafeRec (env : Environment) (name : Name) (d : DefinitionVal) :
    CommandElabM Unit := do
  let .str base "_unsafe_rec" := name
    | throwError "{name} is partial, and only a definition's `._unsafe_rec` copy may be"
  let some (.defnInfo b) := env.find? base
    | throwError "{name} is partial, and {base} is not a definition"
  unless b.safety == .safe do
    throwError "{name} is partial, and {base} is not a safe definition"
  unless moduleOf? env base == moduleOf? env name do
    throwError "{name} is partial, and {base} is declared in another module"
  unless b.type == d.type && b.levelParams == d.levelParams do
    throwError "{name} is partial, and its type or universe parameters are not those of {base}"
  for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
    unless c == name do
      let some info := env.find? c
        | throwError "{name} is partial and refers to {c}, which is not declared"
      if info.isUnsafe || info.isPartial then
        throwError "{name} is partial and refers to {c}, which is partial or unsafe"

/-- Fails unless the declaration `name` rests only on the standard axioms and
compiles to its definition or, for a `partial` copy, has the shape
`checkUnsafeRec` checks. -/
private def checkDeclaration (env : Environment) (name : Name) (info : ConstantInfo) :
    CommandElabM Unit := do
  if info.isAxiom then
    throwError "{name} is an axiom; prove the claim instead"
  for axiomName in ← collectAxioms name do
    unless standardAxioms.contains axiomName do
      throwError "{name} uses the axiom {axiomName}"
  if info matches .opaqueInfo _ then
    throwError "{name} is opaque (`opaque` or `partial def`), so no theorem can unfold it"
  if let .defnInfo d := info then
    if d.safety == .partial then
      checkUnsafeRec env name d
  if isExtern env name then
    throwError "{name} has @[extern], so it runs code the theorems do not describe"
  if Compiler.hasCSimpAttribute env name then
    throwError "{name} has @[csimp], so compiled code runs another definition"
  if hasInitAttr env name || isIOUnitInitFn env name then
    throwError "{name} has @[init], so a running program replaces its value or runs code no theorem describes"
  if info.isUnsafe then
    throwError "{name} is unsafe, so the kernel never checks it"
  if let some impl := Compiler.implementedByAttr.getParam? env name then
    throwError "{name} runs {impl}, so compiled code runs another definition"

/-- Fails unless every declaration of the package `pkg` passes
`checkDeclaration`. -/
def checkDeclarations (pkg : Name) : CommandElabM Unit := do
  let env ← getEnv
  let constants := packageConstants env pkg
  unless constants.any fun (_, info) => info.isTheorem do
    throwError "no {pkg} theorems found"
  for (name, info) in constants do
    checkDeclaration env name info

/-- Adds every declaration of the package `pkg` again, in Lean's kernel, to
the modules the package imports from outside itself, as `lean4checker`
does. -/
def replayDeclarations (pkg : Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut outside : Array Import := #[]
  for (module, data) in packageModules env pkg do
    if data.isModule then
      throwError "{module} uses the module system"
    for info in data.constants do
      constants := constants.insert info.name info
    for imported in data.imports do
      unless pkg.isPrefixOf imported.module || outside.contains imported do
        outside := outside.push imported
  if constants.isEmpty then
    throwError "no {pkg} declarations found"
  let base ← importModules outside {}
  discard <| base.toKernelEnv.replay constants

/-- The modules whose names start with the given package name that the
current file imports, as a list of strings. -/
elab "audited_modules% " pkg:name : term => do
  let modules := packageModules (← getEnv) pkg.getName
  return toExpr (modules.toList.map (toString ·.1))

/-- The `main` of an audit: fails when the library's `[modules]` file (the
one argument), which lists its modules one per line, lists none, or when
one of them is not among `audited`, the modules the audit imports; `root`
names the module that must import them all. An empty list, which a broken
build rule could produce, would pass the comparison without checking
anything. -/
def checkImports (root : String) (audited : List String) (args : List String) : IO UInt32 := do
  let [listing] := args
    | IO.eprintln "usage: audit <the [modules] file of the library>"
      return 2
  let modules := (← IO.FS.readFile listing).splitOn "\n" |>.filter (!·.isEmpty)
  if modules.isEmpty then
    IO.eprintln s!"{listing} lists no modules"
    return 1
  let missing := modules.filter (!audited.contains ·)
  unless missing.isEmpty do
    IO.eprintln s!"{root} does not import {missing}, so the audit does not see their declarations"
    return 1
  return 0

end AuditChecks
