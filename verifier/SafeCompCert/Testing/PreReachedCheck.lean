/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import Lean
import SafeCompCert.CsemTCBNonVacuity
import SafeCompCert.Testing.AxiomCheck

/-!
# Enforced non-vacuity of the trusted per-function statements (checker)

Not trusted (a meta-level check, like `Testing.ProvenanceCheck`).  Used by
`tests/calldag/TcbProvenance.lean` (`#pre_reached_check`, run by `tests/calldag/check_tcb.sh`) and
by its negative test `tests/calldag/pre_reached_negative.lean`.

A trusted statement `CSem_fun_spec_holds S p "<f>" Pre Post` or `CSem_fun_safe S p "<f>" Pre`
holds vacuously when no reachable call of `<f>` satisfies `Pre` (e.g. `Pre = False`).  `check`
requires, for every such statement (given by the caller), a **witness**: a theorem among the
candidates (the caller passes the theorems of the non-trusted modules) whose type is *literally*
`CSem_fun_pre_reached S p "<f>" Pre` (`CsemTCBNonVacuity`: a reachable, returning call of `<f>`
satisfying `Pre`), with *syntactically the same* (`Expr` equality, as the other checks of
`TcbProvenance`) external specification `S`, program `p`, name, variable type and `Pre` as the
statement, and whose proof depends only on `propext`, `Classical.choice`, `Quot.sound`
(`AxiomCheck.nonStandardAxioms`: `collectAxioms` and an independent traversal of the
constant bodies; no `sorryAx`, no new axiom).
-/

open Lean Meta Elab Command

namespace SafeCompCert.Testing.PreReachedCheck

/-- `c a₁ … aₖ` with `c = head` and exactly `k` arguments ↦ the arguments. -/
def appOf? (head : Name) (k : Nat) (e : Expr) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf head && e.getAppNumArgs == k then some e.getAppArgs else none

/-- The key `[S, p, f, X, Pre]` of a statement `CSem_fun_spec_holds S p f Pre Post` or
    `CSem_fun_safe S p f Pre` (implicit variable type `X`), if the type has this shape. -/
def stmtKey? (ty : Expr) : Option (Array Expr) :=
  match appOf? ``SafeCompCert.CsemTCB.CSem_fun_spec_holds 6 ty with
  | some a => some (a.extract 0 5)
  | none => appOf? ``SafeCompCert.CsemTCB.CSem_fun_safe 5 ty

/-- The key `[S, p, f, X, Pre]` of a witness `CSem_fun_pre_reached S p f Pre`. -/
def witnessKey? (ty : Expr) : Option (Array Expr) :=
  appOf? ``SafeCompCert.CsemTCB.CSem_fun_pre_reached 5 ty

/-- The outcome of `check`: violations, number of statements checked, witnesses used. -/
structure Result where
  errs : Array String := #[]
  nStmts : Nat := 0
  used : Array Name := #[]

/-- The standard axioms. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The shape violation message. -/
def shapeMsg (n : Name) : String :=
  s!"{n}: not literally of the form CSem_fun_spec_holds S p f Pre Post or CSem_fun_safe S p f \
    Pre (no definition alias, no leading ∀, no Prop class or structure field; a trusted \
    CD<Alg>Csem module states only these and CSem_safe S p)"

/-- Check every statement of `stmts` (theorem names; other shapes are reported) against the
    witness candidates `cands` (theorem names).  `inst` maps the type of a statement to the
    statement checked (default: itself); an instance whose statements are universally quantified
    over a parameter with a hypothesis passes the instance of the type at a value satisfying the
    hypothesis, and checks that value separately (`RegParamCheck`). -/
def check (stmts cands : Array Name) (inst : Expr → Expr := id) : CoreM Result := do
  let env ← getEnv
  let mut ws : Array (Name × Array Expr) := #[]
  for n in cands do
    if let some (.thmInfo t) := env.find? n then
      if let some k := witnessKey? t.type then ws := ws.push (n, k)
  -- the axioms of every candidate witness, in one shared traversal (`AxiomCheck`)
  let axs : Std.HashMap Name (List Name) :=
    Std.HashMap.ofList (← AxiomCheck.nonStandardAxiomsBatch (ws.map (·.1))).toList
  let mut r : Result := {}
  for n in stmts do
    let some ci := env.find? n
      | r := { r with errs := r.errs.push s!"statement {n} not found" }
    let some key := stmtKey? (inst ci.type)
      | r := { r with errs := r.errs.push (shapeMsg n) }
    r := { r with nStmts := r.nStmts + 1 }
    match ws.find? (fun (_, k) => k == key) with
    | none =>
      r := { r with errs := r.errs.push s!"{n}: no theorem (in a non-trusted module) of type \
        CSem_fun_pre_reached {key[0]!} {key[1]!} {key[2]!} {key[4]!} (a reachable, returning \
        call satisfying the precondition; convention: <fn>_pre_reached in CD<Alg>CsemRun)" }
    | some (w, _) =>
      let bad := axs.getD w []
      if bad.isEmpty then
        unless r.used.contains w do r := { r with used := r.used.push w }
      else
        r := { r with errs := r.errs.push s!"{n}: its witness {w} depends on non-standard \
          axioms {bad}" }
  return r

/-- The theorems declared in the modules `mods` of the environment (compiler-internal names
    skipped). -/
def theoremsOfModules (env : Environment) (mods : Name → Bool) : Array Name := Id.run do
  let names := env.header.moduleNames
  let mut out := #[]
  for i in [0:names.size] do
    unless mods names[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      if n.isInternal then continue
      if let some (.thmInfo _) := env.find? n then out := out.push n
  return out

/-- The module declaring `c` (`none`: the current file, or not found). -/
def moduleOf (env : Environment) (c : Name) : Option Name :=
  -- `(env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!` (`EnvModules.moduleOf?_eq`)
  EnvModules.moduleOf? env c

/-- Does the type `ty` mention `CSem_fun_spec_holds` or `CSem_fun_safe`, directly or through the
    definitions (values) and inductive types (constructor types) declared in a module accepted by
    `unfold` (`none`: the current file)?  This sees through definition aliases (`def MySpec :=
    CSem_fun_spec_holds …`), `Prop` classes or structures whose fields are such statements, and
    leading binders. -/
def mentionsStmt (env : Environment) (unfold : Option Name → Bool) (ty : Expr) : Bool := Id.run do
  let targets := [``SafeCompCert.CsemTCB.CSem_fun_spec_holds, ``SafeCompCert.CsemTCB.CSem_fun_safe]
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := ty.getUsedConstants
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if targets.contains n then return true
    if seen.contains n then continue
    seen := seen.insert n
    unless env.contains n && unfold (moduleOf env n) do continue
    let some ci := env.find? n | continue
    let es : Array Expr := match ci with
      | .defnInfo d => #[d.type, d.value]
      | .thmInfo d => #[d.type]
      | .inductInfo d => #[d.type]
      | .ctorInfo d => #[d.type]
      | _ => #[ci.type]
    let extra : Array Name := match ci with
      | .inductInfo d => d.ctors.toArray
      | _ => #[]
    for e in es do
      for u in e.getUsedConstants do
        unless seen.contains u do stack := stack.push u
    for u in extra do
      unless seen.contains u do stack := stack.push u
  return false

/-- Is the inductive type of the constructor `c` a family of propositions (its type ends in
    `Prop`)? -/
def ctorOfPropType (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.ctorInfo d) => match env.find? d.induct with
    | some (.inductInfo i) => i.type.getForallBody.isProp
    | _ => false
  | _ => false

/-- A theorem genuinely generated by Lean for a type declared by the module: a field projection
    (`getProjectionFnInfo?`: `<Pre>.args_eq`, …), or `<T>.mk.inj` / `.injEq` / `.sizeOf_spec`
    where `<T>.mk` is a constructor of a type that is **not** a family of propositions (Lean
    generates none of these for a `Prop` structure, so a theorem with such a name is
    hand-written). -/
def generatedThm (env : Environment) (n : Name) : Bool :=
  (env.getProjectionFnInfo? n).isSome ||
    (match env.find? n.getPrefix with
      | some (.ctorInfo _) =>
        !ctorOfPropType env n.getPrefix &&
          [`inj, `injEq, `sizeOf_spec].any fun s => n.getString! == s.toString
      | _ => false)

/-- The statements to check among the constants `cs` of a trusted `CD<Alg>Csem` module (all its
    constants: theorems **and** definitions, private and `_`-prefixed names included):

    * every constant whose type mentions `CSem_fun_spec_holds` or `CSem_fun_safe` (`mentionsStmt`,
      through aliases declared in a module accepted by `unfold`) — whatever its kind or name;
    * every other non-internal theorem, except a literal whole-program `CSem_safe S p` and the
      theorems Lean genuinely generates for the module's types (`generatedThm`).

    `check` then reports each selected constant whose type is not literally `CSem_fun_spec_holds
    S p f Pre Post` / `CSem_fun_safe S p f Pre`: an alias, a leading `∀`, a `Prop` class field, …
    is a violation, not silently skipped. -/
def selectStmts (env : Environment) (unfold : Option Name → Bool) (cs : Array Name) :
    Array Name :=
  cs.filter fun n => match env.find? n with
    | some ci =>
      mentionsStmt env unfold ci.type ||
        (match ci with
          | .thmInfo _ => !n.isInternal && !generatedThm env n &&
              (appOf? ``SafeCompCert.CsemTCB.CSem_safe 2 ci.type).isNone
          | _ => false)
    | none => false

/-- All constants declared in the modules `mods` (internal names included). -/
def constantsOfModules (env : Environment) (mods : Name → Bool) : Array Name := Id.run do
  let names := env.header.moduleNames
  let mut out := #[]
  for i in [0:names.size] do
    unless mods names[i]! do continue
    out := out ++ env.header.moduleData[i]!.constNames
  return out

/-- The trusted statements of the modules `CD<Alg>Csem` (`alg? m = some <Alg>`), with their
    `<Alg>`: `selectStmts` on all their constants, aliases unfolded through the trusted modules
    accepted by `unfold`. -/
def csemStatements (env : Environment) (alg? : Name → Option String)
    (unfold : Option Name → Bool) : Array (Name × String) := Id.run do
  let mods := env.header.moduleNames
  let mut out := #[]
  for i in [0:mods.size] do
    let some alg := alg? mods[i]! | continue
    for n in selectStmts env unfold env.header.moduleData[i]!.constNames do
      out := out.push (n, alg)
  return out

/-- The theorems declared in the current file. -/
def localTheorems (env : Environment) : Array Name :=
  env.constants.map₂.foldl (fun acc n ci => match ci with
    | .thmInfo _ => if n.isInternal then acc else acc.push n
    | _ => acc) #[]

/-- Run `check` and report: one summary line, one error per violation (`PRE-REACHED CHECK
    VIOLATION`). -/
def report (what : String) (stmts cands : Array Name) (inst : Expr → Expr := id) :
    CommandElabM Unit := do
  let r ← liftCoreM (check stmts cands inst)
  logInfo m!"PreReached: {r.nStmts} {what} statements checked for a witness \
    CSem_fun_pre_reached (same S/p/function/Pre, standard axioms only); {r.used.size} witness \
    theorems used, {r.errs.size} violations."
  for e in r.errs do logError m!"PRE-REACHED CHECK VIOLATION: {e}"

end SafeCompCert.Testing.PreReachedCheck
