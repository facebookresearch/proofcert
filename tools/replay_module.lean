/-
This file is derived from `src/lean/LeanChecker.lean` of Lean 4 (toolchain v4.33.1), whose notice reads:
  Copyright (c) 2023 Kim Morrison. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Kim Morrison, Sebastian Ullrich
Its function `replayFromImports` was copied and modified (one module replayed exactly, the module's .olean parts
read with `readModuleDataParts`) in the development repository (`verifier/tests/replay_module.lean`).
Modifications Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0: THIRD_PARTY/lean4/LICENSE of this package. This comment was added by
tools/release/export.sh on 2026-12-08.
-/
import Lean

/-!
# Kernel replay of exactly one module (helper of `tests/replay_kernel.sh`)

`leanchecker M` treats `M` as a module-name *prefix*: it replays `M` **and every module below it**
in one process (for the root module `SafeCompCert`, the whole library at once: more than 100 GB of
memory).  This script replays exactly the modules given on the command line, one after the other,
with the same procedure as `leanchecker` (`replayFromImports` of the toolchain's
`src/lean/LeanChecker.lean`, copied): the declarations of the module's .olean (all parts) are
re-added through the kernel to the environment of its imports.

Usage: `lake env lean --run tests/replay_module.lean M ...` (exit code 1 on the first failure).
Not built by Lake (outside `SafeCompCert/`); used by the replay gate `tests/replay_kernel.sh`.
-/
open Lean

unsafe def replayOne (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  let env' ← env.replay newConstants
  IO.println s!"replayed {module}: {newConstants.size} constants"
  env'.freeRegions

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  for a in args do
    try replayOne a.toName
    catch e =>
      IO.eprintln s!"replay_module: kernel replay of {a} failed: {e}"
      return 1
  return 0
