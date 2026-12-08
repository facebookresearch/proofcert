/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.AnyClient.CDInsAt
import SafeCompCert.CsemDirect.Pilot.CDInsTop
import SafeCompCert.CsemDirect.AnyClient.Wrappers

/-!
# PX1 validation: `insertion_sort` of CDInsertionSort in every client

Track `csd-px1` (journal `docs/csemdirect/JOURNAL-px1.md`).

The pilot's body proof (`Pilot.CDIns.insertion_sort_body`) for **any** program `p` that passes the
local-store check and in which the global named `insert_at` is the library's `insert_at`
(`LibCallee p "insert_at" fdC_insert_at`, given by `containsC_fun` for every client containing the
library). The callee facts enter the local context (`hsym`, `hfun`), where `csp_fact` finds them;
the call uses the any-client judgement `CDIns.insert_at_ok … hp` of `insert_at`. The steps are the
pilot's verbatim.
-/

namespace SafeCompCert
namespace CsemDirect
namespace AnyClient
namespace CDIns

open CompCert SafeCompCert.ListSegments SafeCompCert.Testing.CDInsertionSortSrc WP
open Pilot.CDIns (insertionSortSpec insertAtSpec fdC_insertion_sort fdC_insert_at reg
  sorted_take_one name_insert_at)

theorem entry0_insertion_sort : entryCheck PTree.empty fn_insertion_sort = true := by decide
theorem frame0_insertion_sort : frameCheck PTree.empty fn_insertion_sort = true := by decide
theorem declTags_insertion_sort : declTags fn_insertion_sort = [] := by decide

theorem agree_insertion_sort (ce : CompositeEnv) :
    CeAgree ce PTree.empty (declTags fn_insertion_sort) := by
  rw [declTags_insertion_sort]; exact ceAgree_nil _ _

theorem insertion_sort_body (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true) (hcal : LibCallee p "insert_at" fdC_insert_at) :
    ∀ m args x, insertionSortSpec.Pre m args x → Flat (globalenvC p) fdC_insertion_sort m args →
      ∀ n, Wp (Ctx.ofClient S hS p hp) (insertionSortSpec.Post x args m) n E0
        (.Callstate fdC_insertion_sort args .Kstop m) := by
  obtain ⟨bi, hsym, hptr⟩ := hcal
  rw [name_insert_at] at hsym
  have hfun := findFunct_of_ptr hptr
  rintro m args ⟨b, ofs, l⟩ ⟨rfl, hA, hb, hn⟩ hflat n
  dsimp only at hA hb hn
  unfold fdC_insertion_sort
  refine wp_entry_loc_client (f := fn_insertion_sort) entry0_insertion_sort frame0_insertion_sort
    (agree_insertion_sort _) rfl hflat.1 fun e m₂ hL => ?_
  have hL' := hL.mono (W' := reg b ofs l) (fun _ _ h => h.elim)
  have hA₂ := arrayAt_loc hL hA (fun _ _ _ h => h)
  have hbm : 0 < l.length → b < m.nextblock := fun h => hA.lt_next hflat.1 h
  have hnb := hflat.1.nextblockPos
  let IV : Nat → List Int → Mem → Prop := fun i l' mi => 1 ≤ i ∧ i ≤ max l.length 1 ∧
    l'.Perm l ∧ Sorted (l'.take i) ∧
    Loc (globalenvC p) fn_insertion_sort e m (reg b ofs l) mi [some (.Vptr b ofs),
      some (.Vint (Wrd.repr 32 l.length)), some (.Vint (Wrd.repr 32 i))] ∧
    ArrayAt mi b (Ptrofs.unsigned ofs) l'
  let I : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ i l', IV i l' mi
  let Pb : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ i l', IV i l' mi ∧ i < l.length
  let J : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ (i : Nat) (l' : List Int), 1 ≤ i ∧
    i < l.length ∧ l'.Perm l ∧ Sorted (l'.take (i + 1)) ∧
    Loc (globalenvC p) fn_insertion_sort e m (reg b ofs l) mi [some (.Vptr b ofs),
      some (.Vint (Wrd.repr 32 l.length)), some (.Vint (Wrd.repr 32 i))] ∧
    ArrayAt mi b (Ptrofs.unsigned ofs) l'
  let F : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ (l' : List Int) (vs : List (Option Val)), l'.Perm l ∧
    Sorted l' ∧ Loc (globalenvC p) fn_insertion_sort e m (reg b ofs l) mi vs ∧
    ArrayAt mi b (Ptrofs.unsigned ofs) l'
  refine triple_run (P := fun t mi => t = E0 ∧ mi = m₂) (Qn := F) ?_ rfl (conts_body ?_)
    ⟨rfl, rfl⟩
  · refine triple_for (I := I) (by intro h; cases h) ?_
      (triple_for_loop (Pb := Pb) (J := J)
        (Qv := fun v t mi => t = E0 ∧ ∃ i l', IV i l' mi ∧
          v = Val.ofBool (decide ((i : Int) < l.length))) ?_ ?_ ?_ ?_)
    · apply triple_do
      rintro k' N hk t mi ⟨rfl, rfl⟩ j hj
      csp_set'
      intro m₃ hL₃ hs₃
      exact hk _ _ _ ⟨rfl, 1, l, ⟨Nat.le_refl _, by omega, List.Perm.refl _, sorted_take_one l,
        hL₃, arrayAt_store_other' hA₂ hs₃ (by have := hL.next; bomega)
          (fun h => by have := hbm h; have := hL.next; bomega)⟩⟩ j hj
    · rintro k' N hcont t mi ⟨rfl, i, l', hIV⟩ j hj
      obtain ⟨hi1, hi2, hperm, hsort, hLi, hAi⟩ := hIV
      csp_simple
      csp_int
      exact hcont _ _ _ ⟨rfl, i, l', ⟨hi1, hi2, hperm, hsort, hLi, hAi⟩, rfl⟩ j hj
    · rintro v t mi ⟨rfl, i, l', hIV, rfl⟩
      refine ⟨_, boolVal_ofBool _ _ _ _, fun h => ⟨rfl, i, l', hIV, by simpa using h⟩,
        fun h => ⟨rfl, l', _, hIV.2.2.1, ?_, hIV.2.2.2.2.1, hIV.2.2.2.2.2⟩⟩
      have := hIV.2.2.1.length_eq
      simp only [decide_eq_false_iff_not, Int.not_lt] at h
      have h' := hIV.2.2.2.1
      rwa [List.take_of_length_le (by omega)] at h'
    · apply triple_do
      rintro k' N hcont t mi ⟨rfl, i, l', ⟨hi1, hi2, hperm, hsort, hLi, hAi⟩, hilt⟩ j hj
      have hlen := hperm.length_eq
      csp_call insert_at_ok S hS hp
      refine ⟨(b, ofs, l', i), ⟨rfl, hAi, by rw [hlen]; exact hb, show i ≤ 2147483647 by omega,
        show i < l'.length by omega, hsort⟩, ?_⟩
      rintro t₁ v m₃ ⟨rfl, rfl, l'', hA₃, hperm₃, hsort₃, -, ⟨hu₃⟩⟩ -
      have hL₃ := (loc_modifies hLi hu₃ fun q _ o h => by
          have := hbm (by omega); have := h.1; bomega).mono (W' := reg b ofs l)
        (fun b' o' h => by
          rcases h with h | h
          · exact h
          · dsimp only at h; rw [hlen] at h; exact h)
      exact hcont _ _ _ ⟨rfl, i, l'', hi1, hilt, hperm₃.trans hperm, hsort₃, hL₃, hA₃⟩ j hj
    · apply triple_do
      rintro k' N hcont t mi ⟨rfl, i, l', hi1, hilt, hperm, hsort, hLi, hAi⟩ j hj
      csp_incr'
      intro m₄ hL₄ hs₄
      refine hcont _ _ _ ⟨rfl, i + 1, l', ⟨by omega, by omega, hperm, hsort, ?_,
        arrayAt_store_other' hAi hs₄ (by have := hLi.next; bomega)
          (fun h => by have := hbm (by omega); have := hLi.next; bomega)⟩⟩ j hj
      rw [Int.natCast_add, Int.cast_ofNat_Int]; exact hL₄
  · rintro t mi ⟨rfl, l', vs, hperm, hsort, hLi, hAi⟩
    refine ⟨m, _, vs, hLi, fun m' hu hu' => ⟨rfl, rfl, l', ?_, hsort, hperm, ⟨hu⟩⟩⟩
    have hlen := hperm.length_eq
    exact arrayAt_unchanged' hAi hu'
      (fun h => by simp [Mem.validBlock]; have := hbm (by omega); have := hLi.next; bomega)
      (fun _ _ _ => hbm (by omega))

/-- **`insertion_sort` in every client** that passes the local-store check and binds `insert_at`
to the library's function. -/
theorem insertion_sort_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true) (hcal : LibCallee p "insert_at" fdC_insert_at) :
    Transport.SpecOK S p fdC_insertion_sort
      (insertionSortSpec.full (globalenvC p) fdC_insertion_sort) :=
  specOK_client (insertion_sort_body S hS hp hcal)

end CDIns
end AnyClient
end CsemDirect
end SafeCompCert
