/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the MIT license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# A module the declaration walk must reject

`run` has `@[init]`, so a program that imports this module runs it when it
starts, and no theorem describes what it does. `AuditChecksTest.lean` checks
that `AuditChecks.checkDeclarations` rejects it. The walk also fails on a
package with no theorems, so the module has one, and the rejection comes
from `@[init]`.
-/

namespace AuditInitFixture

@[init] def run : IO Unit := pure ()

theorem trivially : True := trivial

end AuditInitFixture
