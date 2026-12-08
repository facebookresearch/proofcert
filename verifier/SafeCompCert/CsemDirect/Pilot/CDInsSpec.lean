/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Pilot.CDInsProg

/-!
# Pilot M4b: specifications of CDInsertionSort

The pre/postconditions of the trusted statements of `Testing/CDInsertionSortCsem.lean`
(`InsertAtPreC`/`InsertAtPostC`, `InsertionSortPreC`/`InsertionSortPostC`), over the restated
vocabulary `WP.ArrayAt`, `WP.Modifies`, `WP.locRange` and the clean `ListSegments.Sorted`; the
logical variables are tuples instead of the trusted `…VarsC` structures (the conversion is in
`Testing/CsemDirectCDInsCheck.lean`).  `main` has no trusted per-function statement: its
specification is what whole-program safety needs (the result is an `int`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDIns

open CompCert SafeCompCert.ListSegments WP

/-- `insert_at(a, k)`, variables `(b, ofs, l, k)`. -/
def insertAtSpec : WP.Spec where
  X := Block × Ptrofs × List Int × Nat
  Pre := fun m args x =>
    args = [.Vptr x.1 x.2.1, .Vint (Wrd.repr 32 x.2.2.2)] ∧
      ArrayAt m x.1 (Ptrofs.unsigned x.2.1) x.2.2.1 ∧
      Ptrofs.unsigned x.2.1 + 4 * x.2.2.1.length ≤ Ptrofs.maxUnsigned + 1 ∧
      x.2.2.2 ≤ 2147483647 ∧ x.2.2.2 < x.2.2.1.length ∧ Sorted (x.2.2.1.take x.2.2.2)
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧ ∃ l', ArrayAt m' x.1 (Ptrofs.unsigned x.2.1) l' ∧ l'.Perm x.2.2.1 ∧
      Sorted (l'.take (x.2.2.2 + 1)) ∧ l'.drop (x.2.2.2 + 1) = x.2.2.1.drop (x.2.2.2 + 1) ∧
      Modifies (locRange x.1 (Ptrofs.unsigned x.2.1)
        (Ptrofs.unsigned x.2.1 + 4 * x.2.2.1.length)) m m'

/-- `insertion_sort(a, n)`, variables `(b, ofs, l)`. -/
def insertionSortSpec : WP.Spec where
  X := Block × Ptrofs × List Int
  Pre := fun m args x =>
    args = [.Vptr x.1 x.2.1, .Vint (Wrd.repr 32 x.2.2.length)] ∧
      ArrayAt m x.1 (Ptrofs.unsigned x.2.1) x.2.2 ∧
      Ptrofs.unsigned x.2.1 + 4 * x.2.2.length ≤ Ptrofs.maxUnsigned + 1 ∧
      x.2.2.length ≤ 2147483647
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧ ∃ l', ArrayAt m' x.1 (Ptrofs.unsigned x.2.1) l' ∧ Sorted l' ∧
      l'.Perm x.2.2 ∧
      Modifies (locRange x.1 (Ptrofs.unsigned x.2.1) (Ptrofs.unsigned x.2.1 + 4 * x.2.2.length)) m m'

/-- The initial contents of `arr`. -/
def arr0 : List Int := [5, 2, 9, 1, 5, 3]

/-- `main()`: from the initial contents of `arr`, an `int` result without event. -/
def mainSpec : WP.Spec where
  X := Unit
  Pre := fun m args _ => args = [] ∧ ArrayAt m arr_blk 0 arr0
  Post := fun _ _ _ t v _ => t = E0 ∧ ∃ r, v = .Vint r

end CDIns
end Pilot
end CsemDirect
end SafeCompCert
