/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Pilot.CDInsAt
import SafeCompCert.CsemDirect.AnyClient.Ctx

/-!
# PX1 validation: `insert_at` of CDInsertionSort in every client

Track `csd-px1` (journal `docs/csemdirect/JOURNAL-px1.md`).

The body proof of the pilot (`Pilot.CDIns.insert_at_body`, over the fixed program
`Pilot.CDIns.p`) restated for **any** program `p` that passes the local-store check, in the
context `Ctx.ofClient S hS p hp`. Differences with the pilot, all at the interface:

* entry by `wp_entry_loc_client`, with the entry and frame checks computed on the **empty**
  composite environment (`entry0_insert_at`, `frame0_insert_at`, by `decide`: no program is
  involved) and the agreement on the tags of the declarations (`declTags fn_insert_at = []`: only
  scalar parameters and locals, so any two environments agree, `agree_insert_at`);
* `globalenvC p` for the pilot's `ge`.

The steps of the body (statement layer, `csp_*` tactics, loop invariant) are the pilot's, verbatim:
nothing in them depended on the program. The pure lemmas (`Shift`, `res`, …) and the specification
`insertAtSpec` are imported from the pilot.
-/

namespace SafeCompCert
namespace CsemDirect
namespace AnyClient
namespace CDIns

open CompCert SafeCompCert.ListSegments SafeCompCert.Testing.CDInsertionSortSrc WP
open Pilot.CDIns

/-- The entry check of `insert_at` on the empty composite environment. -/
theorem entry0_insert_at : entryCheck PTree.empty fn_insert_at = true := by decide
/-- The frame check of `insert_at` on the empty composite environment. -/
theorem frame0_insert_at : frameCheck PTree.empty fn_insert_at = true := by decide
/-- `insert_at` declares only scalars: no tag. -/
theorem declTags_insert_at : declTags fn_insert_at = [] := by decide

theorem agree_insert_at (ce : CompositeEnv) : CeAgree ce PTree.empty (declTags fn_insert_at) := by
  rw [declTags_insert_at]; exact ceAgree_nil _ _

theorem insert_at_body (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true) :
    ∀ m args x, insertAtSpec.Pre m args x → Flat (globalenvC p) fdC_insert_at m args → ∀ n,
      Wp (Ctx.ofClient S hS p hp) (insertAtSpec.Post x args m) n E0
        (.Callstate fdC_insert_at args .Kstop m) := by
  rintro m args ⟨b, ofs, l, k⟩ ⟨rfl, hA, hb, hk, hkl, hs⟩ hflat n
  dsimp only at hA hb hk hkl hs
  unfold fdC_insert_at
  refine wp_entry_loc_client (f := fn_insert_at) entry0_insert_at frame0_insert_at
    (agree_insert_at _) rfl hflat.1
    fun e m₂ hL => ?_
  have hL' := hL.mono (W' := reg b ofs l) (fun _ _ h => h.elim)
  have hA₂ := arrayAt_loc hL hA (fun _ _ _ h => h)
  have hkey := arrayAt_loadv hA₂ hb (i := k) (by omega) (by omega) (by simpa using hkl)
  simp only [Int.toNat_natCast] at hkey
  obtain ⟨hkey1, hkey2⟩ := hA.int hkl
  have hbm : b < m.nextblock := hA.lt_next hflat.1 (by omega)
  have hpos : 1 ≤ b := hA.pos hflat.1 (by omega)
  -- the statement layer from here
  let key := l[k]
  let IF : Nat → List Int → Mem → Prop := fun i cur mi => i ≤ k ∧ Shift l k i cur ∧
    (∀ q (hq1 : i ≤ q) (hq2 : q < k), key < l[q]'(by omega)) ∧
    Loc (globalenvC p) fn_insert_at e m (reg b ofs l) mi [some (.Vptr b ofs), some (.Vint (Wrd.repr 32 k)),
      some (.Vint (Wrd.repr 32 key)), some (.Vint (Wrd.repr 32 ((i : Int) - 1)))] ∧
    ArrayAt mi b (Ptrofs.unsigned ofs) cur
  let I : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ i cur, IF i cur mi
  let Pb : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ i cur, IF i cur mi ∧
    ∃ (_ : 1 ≤ i) (h2 : i - 1 < l.length), key < l[i - 1]
  let Qx : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ i cur, IF i cur mi ∧
    (∀ q (hq : q < l.length), q < i → l[q] ≤ key)
  let P1 : Trace → Mem → Prop := fun t mi => t = E0 ∧
    Loc (globalenvC p) fn_insert_at e m (reg b ofs l) mi [some (.Vptr b ofs), some (.Vint (Wrd.repr 32 k)),
      some (.Vint (Wrd.repr 32 key)), none] ∧ ArrayAt mi b (Ptrofs.unsigned ofs) l
  let F : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ (i : Nat) (vs : List (Option Val)), i ≤ k ∧
    (∀ q (hq1 : i ≤ q) (hq2 : q < k), key < l[q]'(by omega)) ∧
    (∀ q (hq : q < l.length), q < i → l[q] ≤ key) ∧
    Loc (globalenvC p) fn_insert_at e m (reg b ofs l) mi vs ∧ ArrayAt mi b (Ptrofs.unsigned ofs) (res l k i key)
  refine triple_run (P := fun t mi => t = E0 ∧ mi = m₂) (Qn := F) ?_ rfl (conts_body ?_) ⟨rfl, rfl⟩
  · refine triple_seq (R := P1) ?_ (triple_seq (R := I) ?_ (triple_seq (R := Qx) ?_ ?_))
    · apply triple_do
      rintro k' N hk t mi ⟨rfl, rfl⟩ j hj
      csp_set'
      intro m₃ hL₃ hs₃
      exact hk _ _ _ ⟨rfl, hL₃, arrayAt_store_other hA₂ hs₃ (by have := hL.next; bomega)
        (by have := hL.next; bomega)⟩ j hj
    · apply triple_do
      rintro k' N hk t mi ⟨rfl, hL₃, hA₃⟩ j hj
      csp_set'
      intro m₄ hL₄ hs₄
      exact hk _ _ _ ⟨rfl, k, l, Nat.le_refl _, Shift.init hkl, fun q h1 h2 => by omega, hL₄,
        arrayAt_store_other hA₃ hs₄ (by have := hL₃.next; bomega) (by have := hL₃.next; bomega)⟩ j hj
    · refine triple_while (Pb := Pb) (Qv := fun v t mi => t = E0 ∧ ∃ i cur, IF i cur mi ∧
        ((∃ (_ : 1 ≤ i) (h2 : i - 1 < l.length), v = Val.ofBool (decide (key < l[i - 1]))) ∨
          (i = 0 ∧ v = Val.ofBool false))) ?_ ?_ ?_
      · rintro k' N hcont t mi ⟨rfl, i, cur, hIF⟩ j hj
        obtain ⟨hik, hsh, hgt, hLi, hAi⟩ := hIF
        csp_seqand
        csp_int
        by_cases hi1 : 1 ≤ i
        · rw [decide_eq_true (by omega)]
          simp only [↓reduceIte]
          have hlen := hsh.len
          have hl := arrayAt_loadv hAi (by rw [hlen]; exact hb) (i := (i : Int) - 1) (by omega)
            (by omega) (by omega)
          have he : cur[((i : Int) - 1).toNat]'(by omega) = l[i - 1]'(by omega) := by
            have := hsh.get_lo hkl hik (q := i - 1) (by omega)
            simp only [show ((i : Int) - 1).toNat = i - 1 by omega]; exact this
          rw [he] at hl
          obtain ⟨hc1, hc2⟩ := hA.int (i := i - 1) (by omega)
          csp_paren
          csp_int
          exact hcont _ _ _ ⟨rfl, i, cur, ⟨hik, hsh, hgt, hLi, hAi⟩, .inl ⟨hi1, by omega, rfl⟩⟩ j hj
        · rw [decide_eq_false (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hcont _ _ _ ⟨rfl, i, cur, ⟨hik, hsh, hgt, hLi, hAi⟩, .inr ⟨by omega, rfl⟩⟩ j hj
      · rintro v t mi ⟨rfl, i, cur, hIF, hv⟩
        rcases hv with ⟨hi1, hi2, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨_, boolVal_ofBool _ _ _ _, fun h => ⟨rfl, i, cur, hIF, hi1, hi2, by simpa using h⟩,
            fun h => ⟨rfl, i, cur, hIF, fun q hq hqi => ?_⟩⟩
          simp only [decide_eq_false_iff_not, Int.not_lt] at h
          rcases Nat.lt_or_ge q (i - 1) with hq' | hq'
          · have := (List.pairwise_iff_getElem.1 hs) q (i - 1) (by simp; omega)
              (by have := hIF.1; simp; omega) hq'
            simp only [List.getElem_take] at this
            exact Int.le_trans this h
          · obtain rfl : q = i - 1 := by omega
            exact h
        · exact ⟨false, boolVal_ofBool _ _ _ _, fun h => absurd h (by decide),
            fun _ => ⟨rfl, 0, cur, hIF, fun q _ hq => by omega⟩⟩
      · -- the body: a[j + 1] = a[j]; j = j - 1;
        let Mid : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ (i : Nat) (cur : List Int),
          1 ≤ i ∧ i ≤ k ∧ Shift l k (i - 1) cur ∧
          (∀ q (hq1 : i - 1 ≤ q) (hq2 : q < k), key < l[q]'(by omega)) ∧
          Loc (globalenvC p) fn_insert_at e m (reg b ofs l) mi [some (.Vptr b ofs),
            some (.Vint (Wrd.repr 32 k)), some (.Vint (Wrd.repr 32 key)),
            some (.Vint (Wrd.repr 32 ((i : Int) - 1)))] ∧
          ArrayAt mi b (Ptrofs.unsigned ofs) cur
        refine triple_seq (R := Mid) ?_ ?_
        · apply triple_do
          rintro k' N hcont t mi ⟨rfl, i, cur, ⟨hik, hsh, hgt, hLi, hAi⟩, hi1, hi2, hlt⟩ j hj
          have hlen := hsh.len
          have hb' : Ptrofs.unsigned ofs + 4 * cur.length ≤ Ptrofs.maxUnsigned + 1 := by
            rw [hlen]; exact hb
          have hl := arrayAt_loadv hAi hb' (i := (i : Int) - 1) (by omega) (by omega) (by omega)
          have he : cur[((i : Int) - 1).toNat]'(by omega) = l[i - 1]'(by omega) := by
            have := hsh.get_lo hkl hik (q := i - 1) (by omega)
            simp only [show ((i : Int) - 1).toNat = i - 1 by omega]; exact this
          rw [he] at hl
          have hoff := index_offset_sz ofs (ce := (Ctx.ofClient S hS p hp).ge.genvCenv) (ty := T7) rfl (i := (i : Int) - 1 + 1) (by omega) (by omega)
            (len := cur.length) (by omega) hb'
          simp only [show ((i : Int) - 1 + 1).toNat = i by omega] at hoff
          csp_store
          · rw [hoff]; exact hAi.writable i (by omega)
          · intro m₅ hs₅
            rw [hoff] at hs₅
            have hA₅ := arrayAt_store hAi (i := i) (by omega) (hA.int (i := i - 1) (by omega))
              hpos hs₅
            have hL₅ := (loc_store_caller hLi hs₅ hpos hbm).mono (W' := reg b ofs l)
              (fun b' o' h => by
                rcases h with h | ⟨rfl, h1, h2⟩
                · exact h
                · simp only [MemoryChunk.size] at h2
                  exact ⟨rfl, by omega, by omega⟩)
            exact hcont _ _ _ ⟨rfl, i, _, hi1, hik, hsh.step hkl hi1 hik,
              fun q h1 h2 => by
                rcases Nat.lt_or_ge q i with hq | hq
                · obtain rfl : q = i - 1 := by omega
                  exact hlt
                · exact hgt q hq h2, hL₅, hA₅⟩ j hj
        · apply triple_do
          rintro k' N hcont t mi ⟨rfl, i, cur, hi1, hik, hsh, hgt, hLi, hAi⟩ j hj
          csp_set'
          intro m₆ hL₆ hs₆
          refine hcont _ _ _ ⟨rfl, i - 1, cur, ⟨by omega, hsh, hgt, ?_,
            arrayAt_store_other hAi hs₆ (by have := hLi.next; bomega)
              (by have := hLi.next; bomega)⟩⟩ j hj
          rw [show ((i - 1 : Nat) : Int) - 1 = (i : Int) - 1 - 1 by omega]
          exact hL₆
    · -- a[j + 1] = key;
      apply triple_do
      rintro k' N hcont t mi ⟨rfl, i, cur, ⟨hik, hsh, hgt, hLi, hAi⟩, hle⟩ j hj
      have hlen := hsh.len
      have hb' : Ptrofs.unsigned ofs + 4 * cur.length ≤ Ptrofs.maxUnsigned + 1 := by
        rw [hlen]; exact hb
      have hoff := index_offset_sz ofs (ce := (Ctx.ofClient S hS p hp).ge.genvCenv) (ty := T7) rfl (i := (i : Int) - 1 + 1) (by omega) (by omega)
        (len := cur.length) (by omega) hb'
      simp only [show ((i : Int) - 1 + 1).toNat = i by omega] at hoff
      csp_store
      · rw [hoff]; exact hAi.writable i (by omega)
      · intro m₅ hs₅
        rw [hoff] at hs₅
        have hA₅ := arrayAt_store hAi (i := i) (by omega) ⟨hkey1, hkey2⟩ hpos hs₅
        rw [hsh.res hkl hik] at hA₅
        have hL₅ := (loc_store_caller hLi hs₅ hpos hbm).mono (W' := reg b ofs l)
          (fun b' o' h => by
            rcases h with h | ⟨rfl, h1, h2⟩
            · exact h
            · simp only [MemoryChunk.size] at h2
              exact ⟨rfl, by omega, by omega⟩)
        exact hcont _ _ _ ⟨rfl, i, _, hik, hgt, hle, hL₅, hA₅⟩ j hj
  · -- the end of the body: the postcondition
    rintro t mi ⟨rfl, i, vs, hik, hgt, hle, hLi, hAi⟩
    refine ⟨m, _, vs, hLi, fun m' hu hu' => ⟨rfl, rfl, res l k i key, ?_, perm_res hkl hik, ?_,
      drop_res hkl hik key, ⟨hu⟩⟩⟩
    · exact arrayAt_unchanged hAi hu' (by simp [Mem.validBlock]; have := hLi.next; bomega)
        (fun _ _ _ => hbm)
    · rw [take_res hkl hik]
      exact sorted_res hkl hik key hs (fun q hq => hle q (by omega) hq) hgt

/-- **`insert_at` in every client** that passes the local-store check: its judgement against
the pilot's specification. -/
theorem insert_at_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true) :
    Transport.SpecOK S p fdC_insert_at (insertAtSpec.full (globalenvC p) fdC_insert_at) :=
  specOK_client (insert_at_body S hS hp)

end CDIns
end AnyClient
end CsemDirect
end SafeCompCert
