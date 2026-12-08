/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Pilot.CDInsSpec
import SafeCompCert.CsemDirect.Pilot.CDInsList

/-!
# Pilot M4b: `insert_at` of CDInsertionSort, with the statement layer (`WP/Triple.lean`)

```c
void insert_at(int *a, int i) {
  int key = a[i];
  int j = i - 1;
  while (j >= 0 && a[j] > key) {
    a[j + 1] = a[j];
    j = j - 1;
  }
  a[j + 1] = key;
}
```

The body is proved as a chain of triples (`triple_seq`, `triple_while`, `triple_do`); the loop
invariant `IF` says that the array is the original one shifted right by one slot between the
hole `i` (C's `j + 1`) and `k`, and that the shifted elements exceed `key`.
-/

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDIns

open CompCert SafeCompCert.ListSegments SafeCompCert.Testing.CDInsertionSortSrc WP

/-- The array region of `insert_at`. -/
abbrev reg (b : Block) (ofs : Ptrofs) (l : List Int) : Mem.LocPred :=
  locRange b (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + 4 * l.length)

/-- The shifted array with the hole at `i`. -/
structure Shift (l : List Int) (k i : Nat) (cur : List Int) : Prop where
  len : cur.length = l.length
  lo : ∀ q, q < i → cur[q]? = l[q]?
  mid : ∀ q, i < q → q ≤ k → cur[q]? = l[q - 1]?
  hi : ∀ q, k < q → cur[q]? = l[q]?

theorem Shift.res {l cur : List Int} {k i : Nat} (h : Shift l k i cur) (hk : k < l.length)
    (hi : i ≤ k) (key : Int) : cur.set i key = res l k i key := by
  have hl : (cur.set i key).length = l.length := by simp [h.len]
  have hc := h.len
  apply res_eq _ key hk hi hl
  · intro q hq
    have := h.lo q hq
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.some.injEq] at this
    rw [List.getElem_set_ne (by omega)]; exact this
  · simp
  · intro q h1 h2
    have := h.mid q h1 h2
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.some.injEq] at this
    rw [List.getElem_set_ne (by omega)]; exact this
  · intro q h1 h2
    have := h.hi q h1
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.some.injEq] at this
    rw [List.getElem_set_ne (by omega)]; exact this

theorem Shift.init {l : List Int} {k : Nat} (_hk : k < l.length) : Shift l k k l :=
  ⟨rfl, fun _ _ => rfl, fun q h1 h2 => by omega, fun _ _ => rfl⟩

theorem Shift.step {l cur : List Int} {k i : Nat} (h : Shift l k i cur) (hk : k < l.length)
    (h1 : 1 ≤ i) (hi : i ≤ k) :
    Shift l k (i - 1) (cur.set i (l[i - 1]'(by omega))) := by
  have hc := h.len
  refine ⟨by simp [h.len], fun q hq => ?_, fun q hq1 hq2 => ?_, fun q hq => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact h.lo q (by omega)
  · by_cases hqi : q = i
    · subst hqi; rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
    · rw [List.getElem?_set_ne (Ne.symm hqi)]; exact h.mid q (by omega) hq2
  · rw [List.getElem?_set_ne (by omega)]; exact h.hi q hq

theorem Shift.get_lo {l cur : List Int} {k i : Nat} (h : Shift l k i cur) (hk : k < l.length)
    (hi : i ≤ k) {q : Nat} (hq : q < i) :
    cur[q]'(by rw [h.len]; omega) = l[q]'(by omega) := by
  have := h.lo q hq
  rw [List.getElem?_eq_getElem (by rw [h.len]; omega), List.getElem?_eq_getElem (by omega)] at this
  simpa using this

theorem insert_at_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    ∀ m args x, insertAtSpec.Pre m args x → Flat ge fdC_insert_at m args → ∀ n,
      Wp (ctx S hS) (insertAtSpec.Post x args m) n E0 (.Callstate fdC_insert_at args .Kstop m) := by
  rintro m args ⟨b, ofs, l, k⟩ ⟨rfl, hA, hb, hk, hkl, hs⟩ hflat n
  dsimp only at hA hb hk hkl hs
  unfold fdC_insert_at
  refine wp_entry_loc (f := fn_insert_at) entry_insert_at frame_insert_at rfl hflat.1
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
    Loc ge fn_insert_at e m (reg b ofs l) mi [some (.Vptr b ofs), some (.Vint (Wrd.repr 32 k)),
      some (.Vint (Wrd.repr 32 key)), some (.Vint (Wrd.repr 32 ((i : Int) - 1)))] ∧
    ArrayAt mi b (Ptrofs.unsigned ofs) cur
  let I : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ i cur, IF i cur mi
  let Pb : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ i cur, IF i cur mi ∧
    ∃ (_ : 1 ≤ i) (h2 : i - 1 < l.length), key < l[i - 1]
  let Qx : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ i cur, IF i cur mi ∧
    (∀ q (hq : q < l.length), q < i → l[q] ≤ key)
  let P1 : Trace → Mem → Prop := fun t mi => t = E0 ∧
    Loc ge fn_insert_at e m (reg b ofs l) mi [some (.Vptr b ofs), some (.Vint (Wrd.repr 32 k)),
      some (.Vint (Wrd.repr 32 key)), none] ∧ ArrayAt mi b (Ptrofs.unsigned ofs) l
  let F : Trace → Mem → Prop := fun t mi => t = E0 ∧ ∃ (i : Nat) (vs : List (Option Val)), i ≤ k ∧
    (∀ q (hq1 : i ≤ q) (hq2 : q < k), key < l[q]'(by omega)) ∧
    (∀ q (hq : q < l.length), q < i → l[q] ≤ key) ∧
    Loc ge fn_insert_at e m (reg b ofs l) mi vs ∧ ArrayAt mi b (Ptrofs.unsigned ofs) (res l k i key)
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
          Loc ge fn_insert_at e m (reg b ofs l) mi [some (.Vptr b ofs),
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
          have hoff := index_offset_sz ofs (ce := (ctx S hS).ge.genvCenv) (ty := T7) rfl (i := (i : Int) - 1 + 1) (by omega) (by omega)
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
      have hoff := index_offset_sz ofs (ce := (ctx S hS).ge.genvCenv) (ty := T7) rfl (i := (i : Int) - 1 + 1) (by omega) (by omega)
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

theorem insert_at_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_insert_at (insertAtSpec.full ge fdC_insert_at) :=
  specOK_of_wp (c := ctx S hS) (fun _ => trivial) (insert_at_body S hS)

end CDIns
end Pilot
end CsemDirect
end SafeCompCert
