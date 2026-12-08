# Toolchain: final theorem, trusted base, checks

How a C file becomes theorems about the CompCert C semantics (`Csem`), what those theorems mean, and what you must
trust. This page is the summary, and each section links to the file with the detail. Paths are relative to
`verifier/`.

| I want to… | read |
|---|---|
| **Understand** what a result claims | [What the final theorem says](#what-the-final-theorem-says) |
| **Check** a result (audit what is trusted) | [Trusted base](#trusted-base), [toolchain/TRUSTED_BASE.md](toolchain/TRUSTED_BASE.md) |
| **Reproduce** the checks | [Reproduce](#reproduce) |
| **Extend**: prove a new function or library | [PROVE_A_FUNCTION.md](PROVE_A_FUNCTION.md) |


## Workflow

| step | what | produces |
|---|---|---|
| 1. C file → Lean | `tools/csem-extract.sh --name-ids --first-unused 100000 --prog-module foo.c Foo` ([PROVE_A_FUNCTION.md](PROVE_A_FUNCTION.md#4-extraction)) | `Testing/Foo{Src,Prog,Names}.lean`: the CompCert C program `p` |
| 2. Trusted files | pre/postconditions, statements, input domains, written by hand | `Testing/<Mod>{CsemSpec,Csem,AnyClient,Dom}.lean` (names vary per project) |
| 3. Per-function proofs | the WP calculus over `Cstrategy` states (`CsemDirect/WP/`) | one `Transport.SpecOK` judgement per function |
| 4. Transport | `CsemDirect/Transport/Theorems.lean`, `CsemDirect/AnyClient/Wrappers.lean`, record modules `CsemDirect/Record/` | `CSem_fun_spec_holds`, `CSem_fun_safe`, `CSem_safe`, the `_any` forms |
| 5. Non-vacuity (mandatory) | a kernel-evaluated run of the executable `Cstrategy` (`CsemDirect/Exec/`); a coverage proof | `<fn>_pre_reached`, `<fn>_pre_covers` |
| 6. Provenance instance | `Testing/ProvenanceCheck.lean` configured for the project | `Testing/<Mod>Provenance.lean`, run at build time |

The procedure, with `insertion_sort.c` as a worked example: [PROVE_A_FUNCTION.md](PROVE_A_FUNCTION.md).


## What the final theorem says

In plain words: for the program extracted from the C file, every call of the function that `main` can reach and that
meets the precondition reaches no stuck `Csem` state before it returns, and if it returns, it meets the
postcondition. Every reachable state of the whole program can take a `Csem` step or is final. The *any-client* form says the same for every C program that
contains the library verbatim and satisfies the scope premise `SafeCAcceptedWF`.

| form | says | details |
|---|---|---|
| `CSem_safe S p` | every state reachable from an initial state of the closed program `p` can take a `Csem` step or is final (no `Pre`) | [T1.1](toolchain/TRUSTED_BASE.md#t1-1) |
| `CSem_fun_safe S p "f" Pre` | no stuck state, before it returns, in any reachable call of `f` that satisfies `Pre` | [T1.1](toolchain/TRUSTED_BASE.md#t1-1) |
| `CSem_fun_spec_holds S p "f" Pre Post` | every such call that returns satisfies `Post` (partial correctness) | [T1.1](toolchain/TRUSTED_BASE.md#t1-1) |
| `CsemTCBAnyWF.CSem_fun_spec_holds_any S F "f" Pre Post`, `CsemTCBAnyWF.CSem_fun_safe_any S F "f" Pre` | the same in **every** client `q` with `SafeCAcceptedWF q` and `ContainsC q F` (library `F`, no fixed `p`) | [T1.9](toolchain/TRUSTED_BASE.md#t1-9) |
| `CSem_lib_contract S p F L C`, `CsemTCBAnyWF.CSem_lib_contract_any S F L C` | stateful APIs: some representation `r` obeying the laws of the family `L`, every function of `C` safe and correct relative to `r` (`_any`: in every client as above, `r` may depend on the client) | [T1.6](toolchain/TRUSTED_BASE.md#t1-6) |
| `CSem_fun_returns S p "f" Pre`, `CSem_fun_returns_any S F "f" Pre` | may-termination: every reachable call satisfying `Pre` has some run that returns; never a premise | [T1.5](toolchain/TRUSTED_BASE.md#t1-5) |

`S` is `LibcSpecMay.libcMay` or `LibcSpecMay.withMayFail S'` in every statement of record (`S'` an extension of the
libc). `withMayFail` puts may-fail `malloc`, `calloc`, `realloc` entries in front of `S'`
(`LibcSpecMay.lean`), so in a program extracted with the default external `malloc` every allocation may fail, and the
statements give the failure outcomes. A program whose `malloc` is the builtin `EF_malloc`
never fails in `malloc`, even under `libcMay`; no statement of record is about such a
program ([T3.6](toolchain/TRUSTED_BASE.md#t3-6)). The scope premise
`SafeCAcceptedWF p := VerifierWF.checkProgram clientFirstUnused p = [] ∧ LocalStore.checkProgram p = true` is
defined in the trusted `CsemTCBAnyWF.lean` ([T1.9](toolchain/TRUSTED_BASE.md#t1-9)). Memory predicates for
postconditions: [T1.8](toolchain/TRUSTED_BASE.md#t1-8); external specifications: [T3.2](toolchain/TRUSTED_BASE.md#t3-2).


### What the guarantee means for a binary

- The theorems quantify over `CompCert.Step` runs of the program `p` (`CsemTCB.lean`): they are statements about
  `Csem`, not about any compiler's output. Nothing in this tree connects them to a binary.
- A binary compiled by CompCert inherits them only through CompCert's own correctness theorem (in Coq, not part of
  this tree) and the assumption that the exported `p` is the program CompCert compiles.
- For gcc or clang no theorem connects them, terminating runs included: `Csem` makes choices that ISO C leaves
  undefined (signed overflow wraps, `i = i++;` is evaluated), and an optimiser may compile such code differently;
  `Csem` also does not model C11 6.8.5p6 (a side-effect-free loop may be assumed to terminate). Agreement with a gcc or
  clang binary is an external assumption, not proved.
- Memory is unbounded in `Csem`: the stack never overflows ([T3.6](toolchain/TRUSTED_BASE.md#t3-6)).


## Trusted base

To know what a result says, read only:

1. **General vocabulary** (definitions only): `CsemTCB` (the statement heads, `CLib`, `ContainsC`), `CallRun`,
   `CsemTCBMem` with `CsemTCBMemDefs` (`ArrayAt`, `ArrayRO`, `IsInt`, `locRange`, `Modifies`), `NameIdent`; for
   non-vacuity, coverage, termination and library state `CsemTCBNonVacuity`, `CsemTCBPreCover`, `CsemTCBReturns`,
   `CsemTCBLibState`; the scope premise and the any-client forms `CsemTCBAnyWF`.
2. **Per project**: the spec files, the input domains, the statement files `*Csem` and `*AnyClient` (and
   `*Returns`). The full list per project is the `trustedModules` of its provenance instance.
3. **Assumed, not proved**: the port's `Csem` and memory model, `LibcSpec.libc` and `LibcSpecMay.libcMay`, the
   C → Lean front end (`gcc -m64 -E`, `tests/csyntax2lean.lean`, and the selected exporter: either the default Rust
   exporter `compcert-port/tools/csyntax2sexp-rs/` under `--exporter rust` or CompCert 3.17's LGPL-dual OCaml/Coq
   front end `exporter/` / `csyntax2sexp-lgpl` under `--exporter ocaml`; `tools/check-exporters.sh` cross-checks
   that both agree byte-for-byte on a C file; the generated `<Mod>Src.lean` stands for the C file,
   [T3.3](toolchain/TRUSTED_BASE.md#t3-3)), the Lean kernel, your own `Pre`/`Post`.

Everything else is kernel-checked and not trusted: the generators, the WP calculus and its tactics, the transport
and any-client theorems, all proof and record modules. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
Inventory: [toolchain/TRUSTED_BASE.md](toolchain/TRUSTED_BASE.md).

**Licence clean room.** Code under `SafeCompCert/CsemDirect/` and the exporter exclude CompCert files under the INRIA
non-commercial licence. See `NOTICE` and `compcert-port/NOTICE` for the per-file licence inventory.


### Example: reading one result

`Testing/CDInsertionSortCsem.lean` (trusted) states:

```lean
theorem insertionSort_spec :
    CSem_fun_spec_holds LibcSpecMay.libcMay p "insertion_sort" InsertionSortPreC InsertionSortPostC
theorem insertionSort_fun_safe : CSem_fun_safe LibcSpecMay.libcMay p "insertion_sort" InsertionSortPreC
theorem insertionSort_safe : CSem_safe LibcSpecMay.libcMay p
```

| to check | read | required to exist (not trusted) |
|---|---|---|
| what `p` is | `CDInsertionSortSrc.lean` (exporter output), `CDInsertionSortProg.lean` | `CDInsertionSortNames.names_canonical` |
| what the theorem claims | `InsertionSortPreC`/`PostC` in `CDInsertionSortCsemSpec`, `CDSortsSpec`, `CsemTCBMem` | — |
| that `Pre` is satisfiable | — | `insertionSort_pre_reached` (`CDInsertionSortCsemRun`) |
| which inputs are covered | `CDInsertionSortDom` (`D`, `abs`) | `insertionSort_pre_covers` (`CDInsertionSortPreCover`) |
| any client | `CDInsertionSortAnyClientSpec` (`InsertionSortLib : CLib`), `CDInsertionSortAnyClient` | `covered_InsertionSortLib` (`CsemDirect/Record/CDInsertionSortAny`) |

## Reproduce

From `verifier/`:

| what | command |
|---|---|
| build the verifier | `LEAN_NUM_THREADS=4 lake build` |
| axioms of one theorem | `#print axioms <name>` in a scratch file, `lake env lean /tmp/x.lean` |
| no-sorry check | `python3 -I tests/licence/check_nosorry.py <files>` |
| differential exporter check (both exporters built) | `tools/check-exporters.sh [--name-ids] <file.c> ...` |
| kernel replay (from repository root) | `tools/replay.sh -j 8` |


## Limits

- Partial correctness and absence of stuck states only; termination only as an optional non-vacuity statement.
- Fixed-program forms cover only calls reachable from that program's `main`; other callers only through the
  any-client form, for clients that contain the library verbatim and satisfy `SafeCAcceptedWF`
  ([T1.9](toolchain/TRUSTED_BASE.md#t1-9)).
- A postcondition speaks about the entry memory's blocks and the live blocks the call allocates.
- Programs must pass `VerifierWF.Wf` ([WF_USER_GUIDE.md](WF_USER_GUIDE.md)).


## Document map

| file | content |
|---|---|
| [PROVE_A_FUNCTION.md](PROVE_A_FUNCTION.md) | the guide: from a C file to the statements, worked example |
| [WF_USER_GUIDE.md](WF_USER_GUIDE.md) | `VerifierWF` diagnostics and SafeC rewrites |
| [toolchain/TRUSTED_BASE.md](toolchain/TRUSTED_BASE.md) | T1–T4: trusted modules, what they rely on (allocation that may fail: T3.6; front end: T3.3), what is not trusted |

