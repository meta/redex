/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/
import AuditChecks
import AuditInitFixture

/-!
# The checks every audit runs, on input they must reject

- The declaration walk rejects `AuditInitFixture.run`, which has `@[init]`.
  This runs while the file compiles, and the pinned message names the
  check that fired.
- `checkImports` rejects an empty `[modules]` file, and accepts one that
  lists a module the audit imports, so the rejection comes from the empty
  list. This runs as the test's `main`.
-/

open Lean Elab Command

/--
info: AuditInitFixture.run has @[init], so a running program replaces its value or runs code no theorem describes
-/
#guard_msgs in
run_cmd do
  let error? ← try
      AuditChecks.checkDeclarations `AuditInitFixture
      pure none
    catch e => pure (some e)
  let some e := error? | throwError "the walk accepted a declaration with @[init]"
  logInfo e.toMessageData

/-- `checkImports` on a `[modules]` file that holds `contents`, for an audit
that imports only `AuditInitFixture`. -/
def checkImportsOn (contents : String) : IO UInt32 :=
  IO.FS.withTempFile fun handle path => do
    handle.putStr contents
    handle.flush
    AuditChecks.checkImports "AuditChecksTest.lean" ["AuditInitFixture"] [path.toString]

def main : IO UInt32 := do
  unless (← checkImportsOn "") == 1 do
    IO.eprintln "checkImports accepted an empty [modules] file"
    return 1
  unless (← checkImportsOn "AuditInitFixture\n") == 0 do
    IO.eprintln "checkImports rejected a [modules] file whose module the audit imports"
    return 1
  return 0
