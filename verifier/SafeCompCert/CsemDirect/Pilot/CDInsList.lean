/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.ListSegments

/-!
# Pilot M4b: list facts for `insert_at` (CDInsertionSort)

The array during and after `insert_at(a, k)`: `res l k i key` is `l` with `l[k] = key` moved
to position `i`; `res_eq` recognises it from index-wise facts; `perm_res`, `take_res`,
`drop_res`, `sorted_res` give the postcondition.
-/
open SafeCompCert.ListSegments

namespace SafeCompCert.CsemDirect.Pilot.CDIns

macro "list_idx" : tactic => `(tactic| (
  simp only [List.getElem_append, List.length_take, List.length_append, List.getElem_cons,
    List.getElem_take, List.getElem_drop, List.length_drop, List.length_cons, List.getElem_set] at *
  repeat' split
  all_goals first | omega | (congr 1; omega) | rfl | skip))

variable {l : List Int} {k i : Nat}

/-- The result of `insert_at`. -/
def res (l : List Int) (k i : Nat) (key : Int) : List Int :=
  l.take i ++ key :: ((l.drop i).take (k - i) ++ l.drop (k + 1))

theorem res_length (hk : k < l.length) (hi : i ≤ k) (key : Int) :
    (res l k i key).length = l.length := by
  simp only [res, List.length_append, List.length_take, List.length_cons, List.length_drop]; omega

theorem res_eq (cur : List Int) (key : Int) (hk : k < l.length) (hi : i ≤ k)
    (hlen : cur.length = l.length)
    (h1 : ∀ q (hq : q < i), cur[q]'(by omega) = l[q]'(by omega))
    (h2 : cur[i]'(by omega) = key)
    (h3 : ∀ q (hq1 : i < q) (hq2 : q ≤ k), cur[q]'(by omega) = l[q - 1]'(by omega))
    (h4 : ∀ q (hq1 : k < q) (hq2 : q < l.length), cur[q]'(by omega) = l[q]'(by omega)) :
    cur = res l k i key := by
  apply List.ext_getElem (by rw [res_length hk hi, hlen])
  intro q hq _
  rcases Nat.lt_or_ge q i with hqi | hqi
  · rw [h1 q hqi]; simp only [res]; list_idx
  rcases Nat.lt_or_ge i q with hiq | hiq
  · rcases Nat.lt_or_ge k q with hkq | hkq
    · rw [h4 q hkq (by omega)]; simp only [res]; list_idx
    · rw [h3 q hiq hkq]; simp only [res]; list_idx
  · obtain rfl : q = i := by omega
    rw [h2]; simp only [res]; list_idx

theorem perm_res (hk : k < l.length) (hi : i ≤ k) : (res l k i l[k]).Perm l := by
  have e : l = l.take i ++ ((l.drop i).take (k - i) ++ (l[k] :: l.drop (k + 1))) := by
    apply List.ext_getElem (by simp; omega)
    intro q hq _; list_idx
  conv => rhs; rw [e]
  exact List.Perm.append_left _ List.perm_middle.symm

theorem take_res (hk : k < l.length) (hi : i ≤ k) (key : Int) :
    (res l k i key).take (k + 1) = l.take i ++ key :: (l.drop i).take (k - i) := by
  apply List.ext_getElem (by simp [res]; omega)
  intro q _ h2
  have h2' := h2
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at h2'
  simp only [res]; list_idx

theorem drop_res (hk : k < l.length) (hi : i ≤ k) (key : Int) :
    (res l k i key).drop (k + 1) = l.drop (k + 1) := by
  apply List.ext_getElem (by simp [res]; omega)
  intro q hq _; simp only [res]; list_idx

theorem sorted_res (hk : k < l.length) (hi : i ≤ k) (key : Int)
    (hs : Sorted (l.take k))
    (hle : ∀ q (hq : q < i), l[q]'(by omega) ≤ key)
    (hgt : ∀ q (hq1 : i ≤ q) (hq2 : q < k), key < l[q]'(by omega)) :
    Sorted (l.take i ++ key :: (l.drop i).take (k - i)) := by
  have hsplit : l.take k = l.take i ++ (l.drop i).take (k - i) := by
    apply List.ext_getElem (by simp; omega)
    intro q hq _; list_idx
  rw [hsplit] at hs
  unfold Sorted at hs ⊢
  rw [List.pairwise_append] at hs ⊢
  obtain ⟨h1, h2, h12⟩ := hs
  refine ⟨h1, List.pairwise_cons.2 ⟨fun b hb => ?_, h2⟩, fun a ha b hb => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
    simp only [List.length_take, List.length_drop] at hq
    have := hgt (i + q) (by omega) (by omega)
    simp only [List.getElem_take, List.getElem_drop]
    exact Int.le_of_lt this
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hq
    simp only [List.getElem_take]
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hle q (by omega)
    · have := h12 ((l.take i)[q]'(by simp; omega)) (List.getElem_mem _) b hb
      simpa using this

end SafeCompCert.CsemDirect.Pilot.CDIns
