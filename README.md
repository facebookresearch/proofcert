# ProofCert

ProofCert proves in Lean 4 that a C program has no undefined behaviour and meets its functional
specification, against CompCert 3.17's formal C semantics (`Csem`) ported to Lean. C files reach
Lean through the default Rust exporter (`csyntax2sexp-rs`) or the optional OCaml/Rocq exporter
(`csyntax2sexp-lgpl`).

**Related repositories:** [facebookresearch/code-proof](https://github.com/facebookresearch/code-proof)
(the coding-agent verification skill that uses ProofCert in its cert lane) and
[facebookresearch/lean-compcert](https://github.com/facebookresearch/lean-compcert) (the full Lean 4
port of CompCert 3.17).

## Quick start

Requires Lean 4 (`leanprover/lean4:v4.37.0`, Lean core only — no external Lean dependencies).

```sh
cd verifier && LEAN_NUM_THREADS=4 lake build
cd .. && tools/replay.sh -j 8
```

To build the optional OCaml/Rocq exporter and cross-check both exporters on a C file, see
[`exporter/README.md`](exporter/README.md):

```sh
(cd exporter && ./build.sh --opam-switch "$OPAM_SWITCH_PREFIX")
verifier/tools/check-exporters.sh --name-ids verifier/tests/calldag/insertion_sort.c
```

## Repository layout

| Path | Description |
|---|---|
| `compcert-port/` | Lean 4 port of CompCert 3.17's `Csem`, memory model, s-expression loader, and the Rust C exporter (`tools/csyntax2sexp-rs/`) |
| `verifier/` | Trusted statement vocabulary, weakest-precondition calculus (`CsemDirect/`), provenance/non-vacuity checkers, and project scaffolding tools |
| `exporter/` | Optional OCaml/Rocq C exporter (`csyntax2sexp-lgpl`) built from CompCert 3.17's LGPL-dual front-end files |
| `tools/` | Kernel replay script (`tools/replay.sh`) |

## Documentation

- [Proving a C function](verifier/docs/PROVE_A_FUNCTION.md)
- [Well-formedness guide](verifier/docs/WF_USER_GUIDE.md)
- [Toolchain overview](verifier/docs/TOOLCHAIN.md)
- [Trusted computing base](verifier/docs/toolchain/TRUSTED_BASE.md)

## License

- **CompCert-derived files and replacements** (`compcert-port/`, the CompCert-derived files and
  module replacements in `exporter/`, and the 6 CompCert-derived verifier modules listed in
  `NOTICE`): **LGPL-2.1-or-later** (see `compcert-port/COPYING.LGPL-2.1` and
  `compcert-port/NOTICE`). No file in this repository is governed by CompCert's INRIA
  Non-Commercial licence.
- **All other files** (`verifier/`, `tools/`, and our non-CompCert files in `exporter/`):
  **Apache-2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). Full per-file licence
  inventory: [`MANIFEST.tsv`](MANIFEST.tsv).
