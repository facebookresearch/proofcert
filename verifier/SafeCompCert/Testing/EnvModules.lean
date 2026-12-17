/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean.Environment

/-!
# Module of a constant, without building the array of module names (checker helper)

Not trusted.  Shared by the checkers of the trusted base (the generic provenance checker,
`TcbScopeCheck`, `PreReachedCheck`, `ReturnsCheck`, …), which look up the module declaring a constant
for every constant they visit.  (This module names no checker by its module name: the instance guard
`tests/calldag/check_provenance_instances.sh` takes every other file that does for an instance.)

On Lean v4.35, `EnvironmentHeader.moduleNames` was not a stored field: it was
`header.modules.map (·.module)`, so `env.header.moduleNames[i]!` built (and freed) the array of the
names of all the imported modules (3,000 and more in a provenance instance) at every call.
Lean v4.37 stores that array, so `moduleNameAt env i` now reads the cached field directly, and
`moduleNameAt_eq` proves that it is the same function: `moduleNameAt env i =
env.header.moduleNames[i]!` for every `i` (out of range included).  Likewise `moduleOf? env n`
is `(env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!` (`moduleOf?_eq`), the
definition of the module lookups it replaces in the checkers (track compile-perf/checks).
-/

open Lean

namespace SafeCompCert.Testing.EnvModules

/-- `env.header.moduleNames[i]!` (`moduleNameAt_eq`), without building the array of all the module
    names. -/
def moduleNameAt (env : Environment) (i : Nat) : Name :=
  env.header.moduleNames[i]!

theorem moduleNameAt_eq (env : Environment) (i : Nat) :
    moduleNameAt env i = env.header.moduleNames[i]! := by
  rfl

/-- The module declaring the constant `n` (`none`: the current file, or not found):
    `(env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!` (`moduleOf?_eq`). -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => moduleNameAt env i.toNat

theorem moduleOf?_eq (env : Environment) (n : Name) :
    moduleOf? env n = (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]! := by
  simp only [moduleOf?, moduleNameAt_eq]

end SafeCompCert.Testing.EnvModules
