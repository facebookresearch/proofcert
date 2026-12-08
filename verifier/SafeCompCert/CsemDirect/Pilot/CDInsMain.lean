/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Pilot.CDInsSort

/-!
# Pilot M4b: `main` of CDInsertionSort

```c
int main(void) {
  insertion_sort(arr, 6);
  if (arr[0] != 1 || arr[1] != 2 || arr[2] != 3) return 1;
  if (arr[3] != 5 || arr[4] != 5 || arr[5] != 9) return 1;
  return 0;
}
```

A call writing to a global array (`loc_modifies`), then two `||` chains over the sorted array,
explored path by path (the specification only asks for an `int` result).
-/

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDIns

open CompCert SafeCompCert.ListSegments SafeCompCert.Testing.CDInsertionSortSrc WP

theorem main_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    ∀ m args x, mainSpec.Pre m args x → Flat ge fdC_main m args → ∀ n,
      Wp (ctx S hS) (mainSpec.Post x args m) n E0 (.Callstate fdC_main args .Kstop m) := by
  rintro m args ⟨⟩ ⟨rfl, hA⟩ hflat n
  unfold fdC_main
  refine wp_entry_loc (f := fn_main) entry_main frame_main rfl hflat.1 fun e m₂ hL => ?_
  have hA₂ := arrayAt_loc hL hA (fun _ _ _ h => h)
  csp_steps
  csp_call insertion_sort_ok S hS
  refine ⟨(arr_blk, Ptrofs.zero, arr0), ⟨rfl, hA₂, by decide, by decide⟩, ?_⟩
  rintro t₁ v m₃ ⟨rfl, rfl, l', hA₃, hsort, hperm, ⟨hu₃⟩⟩ -
  have hL₃ := loc_modifies hL hu₃ (fun i hi => absurd hi (Nat.not_lt_zero i))
  have hlen : l'.length = 6 := hperm.length_eq
  have hA₃' : ArrayAt m₃ arr_blk (Ptrofs.unsigned Ptrofs.zero) l' := hA₃
  have hb : Ptrofs.unsigned Ptrofs.zero + 4 * l'.length ≤ Ptrofs.maxUnsigned + 1 := by
    rw [hlen]; decide
  have h0 := arrayAt_loadv hA₃' hb (i := 0) (by omega) (by omega) (by simp [hlen])
  have h1 := arrayAt_loadv hA₃' hb (i := 1) (by omega) (by omega) (by simp [hlen])
  have h2 := arrayAt_loadv hA₃' hb (i := 2) (by omega) (by omega) (by simp [hlen])
  have h3 := arrayAt_loadv hA₃' hb (i := 3) (by omega) (by omega) (by simp [hlen])
  have h4 := arrayAt_loadv hA₃' hb (i := 4) (by omega) (by omega) (by simp [hlen])
  have h5 := arrayAt_loadv hA₃' hb (i := 5) (by omega) (by omega) (by simp [hlen])
  simp only [Int.reduceToNat] at h0 h1 h2 h3 h4 h5
  csp_steps
  have hi := fun q (hq : q < l'.length) => hA₃.int hq
  simp only [hlen] at hi
  obtain ⟨a0, a0'⟩ := hi 0 (by omega)
  obtain ⟨a1, a1'⟩ := hi 1 (by omega)
  obtain ⟨a2, a2'⟩ := hi 2 (by omega)
  obtain ⟨a3, a3'⟩ := hi 3 (by omega)
  obtain ⟨a4, a4'⟩ := hi 4 (by omega)
  obtain ⟨a5, a5'⟩ := hi 5 (by omega)
  repeat' (first
    | (csp_ret; intro _ _ _; exact ⟨rfl, _, rfl⟩)
    | csp_step
    | (intro (_ : (_ : Bool) = _))
    | (csp_seqor; csp_int; (try simp (config := { decide := true }) only [↓reduceIte]); try split)
    | (csp_paren; csp_int; (try simp (config := { decide := true }) only [↓reduceIte]); try split))

theorem main_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_main (mainSpec.full ge fdC_main) :=
  specOK_of_wp (c := ctx S hS) (fun _ => trivial) (main_body S hS)

end CDIns
end Pilot
end CsemDirect
end SafeCompCert
