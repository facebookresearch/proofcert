/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.AnyClient.CDInsSort
import SafeCompCert.Testing.CDInsertionClientSrc

/-!
# PX1 validation: the any-client statements of CDInsertionSort, and their instances

Track `csd-px1` (journal `docs/csemdirect/JOURNAL-px1.md`).

From the body proofs generic in the client (`CDIns.insert_at_ok`, `CDIns.insertion_sort_ok`), for
every external specification `S` with `ExtHides S`:

* the libraries `InsertAtLib`, `InsertionSortLib` (the same terms as the trusted
  `Testing.CDInsertionSortAnyClient.InsertAtLib` / `InsertionSortLib`, checked by `rfl` in
  `Testing/CsemDirectAnyClientCheck.lean`);
* **any-client statements** over the approved premise (`TCB.SafeCAcceptedWF`):
  `insertionSort_spec_any`, `insertAt_spec_any`, `insertionSort_fun_safe_any`,
  `insertAt_fun_safe_any`, with the pilot's specifications;
* **a library contract in every client** (`cdins_contract_any`): the two functions as one bundle
  under the law family `libStateLaws [] ()` (no state variable; the representation `fun _ _ =>
  True`), through the bundling lemma `lib_contract_any_of_specOK`. It exercises the lib-contract
  wrapper; it is not a statement of record (CDInsertionSort has none); the same contract through the
  entry-invariant wrapper (`cdins_contract_any_inv`, `lib_contract_any_of_specOK_inv`);
* **instances** (no fixed-program body proof used): at the pilot's program `Pilot.CDIns.p`
  (`accepted_p`, `contains_p`; the original program is a client of its own library):
  `insertionSort_spec_fixed`, `insertAt_spec_fixed`, `insertionSort_fun_safe_fixed`,
  `insertAt_fun_safe_fixed`, `cdins_contract_fixed`; at a **second client**
  `tests/calldag/clients/insertion_client.c` (`pc`, from the generated
  `Testing.CDInsertionClientSrc`; a different `main`, a stack array; `accepted_pc` by one kernel
  computation of both checks, `contains_pc` by evaluation of the two symbol lookups):
  `client_insertionSort_spec`, `client_insertAt_spec`, `client_insertionSort_fun_safe`,
  `client_insertAt_fun_safe`. These two programs are witnesses that the premises of the any-client
  statements are satisfiable.
-/

namespace SafeCompCert
namespace CsemDirect
namespace AnyClient
namespace CDIns

open CompCert SafeCompCert.CsemTCB WP
open Pilot.CDIns (insertionSortSpec insertAtSpec fdC_insertion_sort fdC_insert_at name_insert_at
  name_insertion_sort)

/-! ## The libraries -/

/-- The library `insert_at`. -/
def InsertAtLib : CLib where
  funs := [⟨"insert_at", .Internal Testing.CDInsertionSortSrc.fn_insert_at⟩]

/-- The library `insertion_sort` with its callee `insert_at`. -/
def InsertionSortLib : CLib where
  funs := [⟨"insert_at", .Internal Testing.CDInsertionSortSrc.fn_insert_at⟩,
    ⟨"insertion_sort", .Internal Testing.CDInsertionSortSrc.fn_insertion_sort⟩]

theorem insertAt_mem : (⟨"insert_at", .Internal Testing.CDInsertionSortSrc.fn_insert_at⟩ : CFunDef) ∈
    InsertionSortLib.funs := List.mem_cons_self ..

theorem insertionSort_mem :
    (⟨"insertion_sort", .Internal Testing.CDInsertionSortSrc.fn_insertion_sort⟩ : CFunDef) ∈
      InsertionSortLib.funs := List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)

/-- The judgement of `insertion_sort` in every client of `InsertionSortLib`. -/
theorem insertion_sort_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hacc : TCB.SafeCAcceptedWF p) (hc : ContainsC p InsertionSortLib) :
    Transport.SpecOK S p fdC_insertion_sort
      (insertionSortSpec.full (globalenvC p) fdC_insertion_sort) :=
  insertion_sort_ok S hS hacc.check (containsC_fun hc insertAt_mem)

/-! ## Any-client statements -/

/-- **Partial correctness of `insertion_sort`, in every client** (approved premise). -/
theorem insertionSort_spec_any (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    TCB.CSem_fun_spec_holds_any S InsertionSortLib "insertion_sort" insertionSortSpec.Pre
      insertionSortSpec.Post :=
  fun_spec_holds_any_of_specOK hS insertionSort_mem rfl fun _ hacc hc =>
    insertion_sort_ok_lib S hS hacc hc

/-- **No undefined behaviour in the calls of `insertion_sort`, in every client.** -/
theorem insertionSort_fun_safe_any (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    TCB.CSem_fun_safe_any S InsertionSortLib "insertion_sort" insertionSortSpec.Pre :=
  fun_safe_any_of_specOK hS insertionSort_mem rfl fun _ hacc hc =>
    insertion_sort_ok_lib S hS hacc hc

/-- **Partial correctness of `insert_at`, in every client.** -/
theorem insertAt_spec_any (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    TCB.CSem_fun_spec_holds_any S InsertAtLib "insert_at" insertAtSpec.Pre insertAtSpec.Post :=
  fun_spec_holds_any_of_specOK hS (List.mem_singleton.2 rfl) rfl fun _ hacc _ =>
    insert_at_ok S hS hacc.check

/-- **No undefined behaviour in the calls of `insert_at`, in every client.** -/
theorem insertAt_fun_safe_any (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    TCB.CSem_fun_safe_any S InsertAtLib "insert_at" insertAtSpec.Pre :=
  fun_safe_any_of_specOK hS (List.mem_singleton.2 rfl) rfl fun _ hacc _ =>
    insert_at_ok S hS hacc.check

/-! ## A library contract over the two functions -/

/-- The contract entry of `insert_at` (no dependence on the view or the representation). -/
def insertAtC : FunContract (Mem → Unit → Prop) :=
  ⟨"insert_at", insertAtSpec.X, fun _ _ => insertAtSpec.Pre, fun _ _ => insertAtSpec.Post⟩

/-- The contract entry of `insertion_sort`. -/
def insertionSortC : FunContract (Mem → Unit → Prop) :=
  ⟨"insertion_sort", insertionSortSpec.X, fun _ _ => insertionSortSpec.Pre,
    fun _ _ => insertionSortSpec.Post⟩

/-- The trivial representation is lawful for `libStateLaws [] ()` in every program. -/
theorem laws_true (p : CsyntaxProgram) (V : LibView) :
    (libStateLaws [] ()).laws p V (fun _ _ => True) :=
  ⟨fun _ _ _ h _ => h, fun _ _ => trivial⟩

/-- **The bundle `[insert_at, insertion_sort]` as a library contract in every client.** -/
theorem cdins_contract_any (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    TCB.CSem_lib_contract_any S InsertionSortLib (libStateLaws [] ()) [insertAtC, insertionSortC] :=
  lib_contract_any_of_specOK hS fun p hacc hc => by
    refine ⟨fun _ _ => True, laws_true p _, fun c hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨_, insertAt_mem, rfl, insert_at_ok S hS hacc.check⟩
    · rcases List.mem_singleton.1 hc' with rfl
      exact ⟨_, insertionSort_mem, rfl, insertion_sort_ok_lib S hS hacc hc⟩

/-- The same contract through the entry-invariant wrapper `lib_contract_any_of_specOK_inv`
(invariant `True`, judgements weakened by `specOK_withInv`): a use of the form M10 needs for
library facts outside the representation. -/
theorem cdins_contract_any_inv (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    TCB.CSem_lib_contract_any S InsertionSortLib (libStateLaws [] ()) [insertAtC, insertionSortC] :=
  lib_contract_any_of_specOK_inv hS fun p hacc hc => by
    refine ⟨fun _ _ => True, laws_true p _, fun c hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨_, insertAt_mem, rfl, fun _ _ => True, fun _ _ _ _ _ _ _ => trivial,
        specOK_withInv (insert_at_ok S hS hacc.check)⟩
    · rcases List.mem_singleton.1 hc' with rfl
      exact ⟨_, insertionSort_mem, rfl, fun _ _ => True, fun _ _ _ _ _ _ _ => trivial,
        specOK_withInv (insertion_sort_ok_lib S hS hacc hc)⟩

/-! ## Instance: the original program -/

/-- The pilot's program satisfies the approved premise (the two checks of the pilot). -/
theorem accepted_p : TCB.SafeCAcceptedWF Pilot.CDIns.p := ⟨Pilot.CDIns.wf_p, Pilot.CDIns.check_p⟩

/-- The pilot's program contains the library. -/
theorem contains_p : ContainsC Pilot.CDIns.p InsertionSortLib := by
  refine containsC_of_funs rfl rfl rfl fun e he => ?_
  rcases List.mem_cons.1 he with rfl | he
  · exact ⟨_, by rw [name_insert_at]; exact Pilot.CDIns.symb_insert_at, Pilot.CDIns.fptr_insert_at⟩
  · rcases List.mem_singleton.1 he with rfl
    exact ⟨_, by rw [name_insertion_sort]; exact Pilot.CDIns.symb_insertion_sort,
      Pilot.CDIns.fptr_insertion_sort⟩

theorem contains_p_ins : ContainsC Pilot.CDIns.p InsertAtLib :=
  containsC_of_funs rfl rfl rfl fun e he => by
    rcases List.mem_singleton.1 he with rfl
    exact containsC_fun contains_p insertAt_mem

theorem insertionSort_spec_fixed (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S Pilot.CDIns.p "insertion_sort" insertionSortSpec.Pre
      insertionSortSpec.Post :=
  fun_spec_holds_of_any (insertionSort_spec_any S hS) accepted_p contains_p

theorem insertionSort_fun_safe_fixed (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S Pilot.CDIns.p "insertion_sort" insertionSortSpec.Pre :=
  fun_safe_of_any (insertionSort_fun_safe_any S hS) accepted_p contains_p

theorem insertAt_spec_fixed (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S Pilot.CDIns.p "insert_at" insertAtSpec.Pre insertAtSpec.Post :=
  fun_spec_holds_of_any (insertAt_spec_any S hS) accepted_p contains_p_ins

theorem insertAt_fun_safe_fixed (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S Pilot.CDIns.p "insert_at" insertAtSpec.Pre :=
  fun_safe_of_any (insertAt_fun_safe_any S hS) accepted_p contains_p_ins

theorem cdins_contract_fixed (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_lib_contract S Pilot.CDIns.p InsertionSortLib (libStateLaws [] ())
      [insertAtC, insertionSortC] :=
  lib_contract_of_any (cdins_contract_any S hS) accepted_p contains_p

/-! ## Instance: a second client (`tests/calldag/clients/insertion_client.c`) -/

section Client

open Testing.CDInsertionClientSrc

set_option maxRecDepth 100000

theorem mk_ok_pc : Exec.VecDemo.isOK (makeProgram types defs pub mainId) = true := by
  decide +kernel

/-- The second client: another `main` (a stack array sorted, a direct call of `insert_at`). -/
def pc : CsyntaxProgram := Exec.VecDemo.getOK _ mk_ok_pc

/-- The second client satisfies the approved premise (one kernel computation of both checks). -/
theorem accepted_pc : TCB.SafeCAcceptedWF pc := by decide +kernel

theorem contains_pc : ContainsC pc InsertionSortLib := by
  refine containsC_of_funs rfl rfl rfl fun e he => ?_
  rcases List.mem_cons.1 he with rfl | he
  · exact ⟨_, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  · rcases List.mem_singleton.1 he with rfl
    exact ⟨_, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem contains_pc_ins : ContainsC pc InsertAtLib :=
  containsC_of_funs rfl rfl rfl fun e he => by
    rcases List.mem_singleton.1 he with rfl
    exact containsC_fun contains_pc insertAt_mem

theorem client_insertionSort_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S pc "insertion_sort" insertionSortSpec.Pre insertionSortSpec.Post :=
  fun_spec_holds_of_any (insertionSort_spec_any S hS) accepted_pc contains_pc

theorem client_insertionSort_fun_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S pc "insertion_sort" insertionSortSpec.Pre :=
  fun_safe_of_any (insertionSort_fun_safe_any S hS) accepted_pc contains_pc

theorem client_insertAt_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S pc "insert_at" insertAtSpec.Pre insertAtSpec.Post :=
  fun_spec_holds_of_any (insertAt_spec_any S hS) accepted_pc contains_pc_ins

theorem client_insertAt_fun_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S pc "insert_at" insertAtSpec.Pre :=
  fun_safe_of_any (insertAt_fun_safe_any S hS) accepted_pc contains_pc_ins

end Client

end CDIns
end AnyClient
end CsemDirect
end SafeCompCert
