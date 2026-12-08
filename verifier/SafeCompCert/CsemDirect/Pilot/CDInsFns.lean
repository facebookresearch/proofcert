/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Pilot.CDInsMain

/-!
# Csem-direct pilot: the hand-written part of the final statements about `tests/calldag/insertion_sort.c`

The module that the generated `CDInsTop` imports (`tools/csd-wp/gen_wp.py`; never written by the
generator): through `CDInsMain`, the judgements `<f>_ok` of the functions with trusted statements and
`main_ok`, and here the precondition of `main` at the initial memory (`mainPre_init`, by one kernel
computation, `initCheck_p`).  The text below was moved unchanged from the hand-written `CDInsTop`.
-/

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDIns

open CompCert SafeCompCert.Testing.CDInsertionSortSrc
open WP

/-! ## The initial memory -/

/-- The `int` at `(b, o)` is `z` and writable (boolean check). -/
def cellB (m : Mem) (b : Block) (o : Int) (z : Int) : Bool :=
  (match Mem.load .Mint32 m b o with
   | some (.Vint w) => w == Wrd.repr 32 z
   | _ => false) && Mem.validAccess m .Mint32 b o .Writable

theorem cellB_sound {m : Mem} {b : Block} {o z : Int} (h : cellB m b o z = true) :
    Mem.load .Mint32 m b o = some (.Vint (Wrd.repr 32 z)) ∧
      Mem.validAccess m .Mint32 b o .Writable = true := by
  unfold cellB at h
  rw [Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  have h1 := h.1
  split at h1
  · rename_i w hw
    rw [hw, eq_of_beq h1]
  · cases h1

/-- The global `arr` of the initial memory holds `arr0`, writable. -/
def initCheck (m0 : Mem) : Bool :=
  (List.range 6).all (fun i => cellB m0 arr_blk (4 * i) (arr0.getD i 0))

theorem initCheck_p :
    (match Genv.initMem p.toProgram with
     | some m0 => initCheck m0
     | none => true) = true := by decide +kernel

theorem mainPre_init {m0 : Mem} (hm : Genv.initMem p.toProgram = some m0) :
    mainSpec.Pre m0 [] () := by
  have h := initCheck_p
  rw [hm] at h
  simp only [initCheck, List.all_eq_true, List.mem_range] at h
  have hc : ∀ i (hi : i < arr0.length), cellB m0 arr_blk (4 * i) arr0[i] = true := fun i hi => by
    have := h i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    exact this
  refine ⟨rfl, fun x hx => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [arr0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  · have := (cellB_sound (hc i hi)).1
    rw [Int.zero_add]; exact this
  · have := (cellB_sound (hc i hi)).2
    rw [Int.zero_add]; exact this

end CDIns
end Pilot
end CsemDirect
end SafeCompCert
