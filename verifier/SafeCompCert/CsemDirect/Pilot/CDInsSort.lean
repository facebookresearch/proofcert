/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Pilot.CDInsAt

/-!
# Pilot M4b: `insertion_sort` of CDInsertionSort

```c
void insertion_sort(int *a, int n) {
  int i;
  for (i = 1; i < n; i++) {
    insert_at(a, i);
  }
}
```

A `for` loop (`triple_for`, `triple_for_loop`) around a call whose callee writes to the
caller's array (`loc_modifies`, footprint the array).
-/

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDIns

open CompCert SafeCompCert.ListSegments SafeCompCert.Testing.CDInsertionSortSrc WP

theorem sorted_take_one (l : List Int) : Sorted (l.take 1) := by
  cases l <;> simp [Sorted]

theorem insertion_sort_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    ∀ m args x, insertionSortSpec.Pre m args x → Flat ge fdC_insertion_sort m args → ∀ n,
      Wp (ctx S hS) (insertionSortSpec.Post x args m) n E0
        (.Callstate fdC_insertion_sort args .Kstop m) := by
  rintro m args ⟨b, ofs, l⟩ ⟨rfl, hA, hb, hn⟩ hflat n
  dsimp only at hA hb hn
  unfold fdC_insertion_sort
  refine wp_entry_loc (f := fn_insertion_sort) entry_insertion_sort frame_insertion_sort rfl
    hflat.1 fun e m₂ hL => ?_
  have hL' := hL.mono (W' := reg b ofs l) (fun _ _ h => h.elim)
  have hA₂ := arrayAt_loc hL hA (fun _ _ _ h => h)
  have hbm : 0 < l.length → b < m.nextblock := fun h => hA.lt_next hflat.1 h
  have hnb := hflat.1.nextblockPos
  let IV : Nat → List Int → Mem → Prop := fun i l' mi => 1 ≤ i ∧ i ≤ max l.length 1 ∧
    l'.Perm l ∧ Sorted (l'.take i) ∧
    Loc ge fn_insertion_sort e m (reg b ofs l) mi [some (.Vptr b ofs),
      some (.Vint (Wrd.repr 32 l.length)), some (.Vint (Wrd.repr 32 i))] ∧
    ArrayAt mi b (Ptrofs.unsigned ofs) l'
  let I : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ i l', IV i l' mi
  let Pb : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ i l', IV i l' mi ∧ i < l.length
  let J : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ (i : Nat) (l' : List Int), 1 ≤ i ∧
    i < l.length ∧ l'.Perm l ∧ Sorted (l'.take (i + 1)) ∧
    Loc ge fn_insertion_sort e m (reg b ofs l) mi [some (.Vptr b ofs),
      some (.Vint (Wrd.repr 32 l.length)), some (.Vint (Wrd.repr 32 i))] ∧
    ArrayAt mi b (Ptrofs.unsigned ofs) l'
  let F : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ (l' : List Int) (vs : List (Option Val)), l'.Perm l ∧
    Sorted l' ∧ Loc ge fn_insertion_sort e m (reg b ofs l) mi vs ∧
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
      csp_call insert_at_ok S hS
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

theorem insertion_sort_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_insertion_sort (insertionSortSpec.full ge fdC_insertion_sort) :=
  specOK_of_wp (c := ctx S hS) (fun _ => trivial) (insertion_sort_body S hS)

end CDIns
end Pilot
end CsemDirect
end SafeCompCert
