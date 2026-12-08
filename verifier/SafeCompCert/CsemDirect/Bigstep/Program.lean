/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Bigstep.ToSteps

/-!
# Big-step to small-step: whole programs

Port of the termination half of CompCert 3.17 `cfrontend/Cstrategy.v` (LGPL)
`bigstep_semantics_sound` (Coq lines 3039–3054): a terminating big-step execution of
`main` (`ProgramTerminates S p t r`, Coq's `bigstep_program_terminates p t r`, line 3016) is a
terminating run of the strategy semantics `Cstrategy.semantics S p` with the same trace
and the same return value.  The divergence half is not ported (partial correctness only).

Lean-only addition: the strategy run is also a run of the nondeterministic Csem
(`Cstrategy.csemSemantics S p`, the port's `Smallstep` packaging of `CompCert.Step`),
because a strategy run that ends in a final state never goes through `Stuckstate`
(`star_csem_of_star_strategy`, from the port's `Cstrategy.stepSimulationNonstuck`).

| Coq | Lean |
|---|---|
| `bigstep_semantics_sound` (termination half) | `bigstep_program_terminates_sound` |
| `Terminates` behaviour of `Cstrategy.semantics p` | `Smallstep.Terminates (Cstrategy.semantics S p) t r` |
-/

namespace SafeCompCert
namespace CsemDirect
namespace Bigstep

open CompCert

/-- A terminating big-step execution of `main` gives a strategy run from an initial
    state to the final state `Returnstate (Vint r) Kstop m'`, with the same trace. -/
theorem program_terminates_to_steps {S : ExtSpec} {p : CsyntaxProgram} {t : Trace}
    {r : I32} (h : ProgramTerminates S p t r) :
    ∃ s0 m', InitialState p s0 ∧
      Smallstep.Star (Cstrategy.Step S (globalenvC p)) s0 t
        (.Returnstate (.Vint r) .Kstop m') ∧
      FinalState (.Returnstate (.Vint r) .Kstop m') r := by
  obtain ⟨b, f, m0, m1, _, _, hinit, hsym, hfun, hty, hcall⟩ := h
  exact ⟨_, m1, .initial_state_intro b f m0 hinit hsym hfun hty,
    eval_funcall_to_steps hcall .Kstop rfl, .final_state_intro r m1⟩

/-- CompCert's `bigstep_semantics_sound`, termination half: big-step termination of the
    program implies termination of the strategy semantics with the same trace and
    result. -/
theorem bigstep_program_terminates_sound {S : ExtSpec} {p : CsyntaxProgram} {t : Trace}
    {r : I32} (h : ProgramTerminates S p t r) :
    Smallstep.Terminates (Cstrategy.semantics S p) t r := by
  obtain ⟨s0, m', hinit, hstar, hfin⟩ := program_terminates_to_steps h
  exact ⟨s0, _, hinit, hstar, hfin⟩

/-! ## From strategy runs to Csem runs -/

theorem strategy_no_step_from_stuck {S : ExtSpec} {ge : CGenv} {t : Trace} {s : CState} :
    ¬ Cstrategy.Step S ge .Stuckstate t s := by
  rintro (h | h) <;> cases h

/-- A strategy run that does not end in `Stuckstate` is a Csem run. -/
theorem star_csem_of_star_strategy {S : ExtSpec} {ge : CGenv} {s s' : CState} {t : Trace}
    (h : Smallstep.Star (Cstrategy.Step S ge) s t s') (hs' : s' ≠ .Stuckstate) :
    Smallstep.Star (CompCert.Step S ge) s t s' := by
  induction h with
  | refl => exact .refl _
  | @step s1 s2 s3 t1 t2 hstep htail ih =>
      have h2 : s2 ≠ .Stuckstate := by
        rintro rfl
        cases htail with
        | refl => exact hs' rfl
        | step hst _ => exact strategy_no_step_from_stuck hst
      exact (Cstrategy.stepSimulationNonstuck hstep h2).toStar.trans (ih hs')

/-- Big-step termination of the program implies termination of the nondeterministic
    Csem semantics, with the same trace and result. -/
theorem bigstep_program_terminates_csem {S : ExtSpec} {p : CsyntaxProgram} {t : Trace}
    {r : I32} (h : ProgramTerminates S p t r) :
    Smallstep.Terminates (Cstrategy.csemSemantics S p) t r := by
  obtain ⟨s0, m', hinit, hstar, hfin⟩ := program_terminates_to_steps h
  exact ⟨s0, _, hinit, star_csem_of_star_strategy hstar (by simp), hfin⟩

end Bigstep
end CsemDirect
end SafeCompCert
