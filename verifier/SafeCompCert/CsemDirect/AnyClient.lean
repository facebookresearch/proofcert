/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the licence-clean verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.AnyClient.TCBAny
import SafeCompCert.CsemDirect.AnyClient.Contains
import SafeCompCert.CsemDirect.AnyClient.Ctx
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.AnyClient.CDInsAt
import SafeCompCert.CsemDirect.AnyClient.CDInsSort
import SafeCompCert.CsemDirect.AnyClient.CDInsTop

/-!
# Any-client `CsemWP` context (M10 prerequisite PX1)

Track `csd-px1` (`docs/csemdirect/MIGRATION_MINIZ_CJSON.md` §4.3, §5.2 row PX1; journal
`docs/csemdirect/JOURNAL-px1.md`). Per-function proofs generic in the client program, so that
each library function is proved once and every fixed-program statement is an instance.

* `AnyClient.TCBAny`: the approved scope premise `TCB.SafeCAcceptedWF` (body
  `VerifierWF.checkProgram clientFirstUnused p = [] ∧ LocalStore.checkProgram p = true`) and the
  any-client forms `TCB.CSem_fun_spec_holds_any`, `TCB.CSem_fun_safe_any`, `TCB.CSem_lib_contract_any`
  over it: since track csd-b1, `export` aliases of the trusted constants of `CsemTCBAnyWF` (written
  first here as local definitions); the fixed-program vocabulary (`CsemTCB`, `CsemTCBLibState`) is
  imported as is (clean since M1);
* `AnyClient.Contains`: what `ContainsC p F` gives the proofs (library callees, composites,
  variables) and composite-environment agreement (`CeAgree`, `entryCheck_agree`,
  `frameCheck_agree`);
* `AnyClient.Ctx`: `Ctx.ofClient`, `Ctx.ofClientTable`, `table_ok_client`, entry rules from checks
  on a reference composite environment (`wp_entry_loc_client`, `table_entry_loc_client`,
  `wp_entry_locA_client`, `table_entry_locA_client`);
* `AnyClient.Wrappers`: fixed-program and any-client wrappers from `SpecOK` (also with an extra entry
  invariant, `*_inv`), the general forms,
  changes of logical variables, the bundling lemmas of library contracts (`BundleOK`,
  `bundleOK_of_specOK`, `lib_contract_any_of_specOK`), the instance lemmas (`*_of_any`);
* validation on CDInsertionSort (`AnyClient.CDInsAt`, `CDInsSort`, `CDInsTop`): the pilot's body
  proofs restated for every client, the any-client statements, a library contract in every client,
  and the instances at the original program and at a second client (`AnyClient.CDQSRec` is imported
  separately by `Tests.lean` and `CDStmt.QS.Rec`).
-/
