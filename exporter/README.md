# csyntax2sexp-lgpl: the licence-clean C -> s-expression exporter (sources)

The exporter is the **C -> `p` step** of the verifier: it parses and elaborates a C file with CompCert 3.17's LGPL
front end (`cparser/`, `cfrontend/C2C.ml`, patched) and prints the CompCert C (Csyntax) program as an s-expression,
which the printer `tests/csyntax2lean.lean` of the development repository turns into the `<Mod>Src` modules of this
package. This step is trusted (`verifier/docs/toolchain/TRUSTED_BASE.md` T3.3): nothing in the package checks `p` against the C source.
These sources let anyone rebuild the exporter, rerun it on the C files and compare its output with the `<Mod>Src`
modules (the printer and the C files are in the development repository).

## What is here

- our sources: `compcert-port/tools/ExportSexp.ml` and `compcert-port/tools/lgpl-exporter/` (the driver, the
  initializer translator, the replacements of CompCert's driver modules, the patched `C2C.ml` and `CPragmas.ml`, the
  extraction driver, the link gate `lgpl_provenance.py`), `build.sh`;
- `compcert-3.17/`: the 85 CompCert 3.17 files that the build needs, verbatim (all on the LGPL-dual list of
  CompCert's LICENSE, distributed under the LGPL option), with CompCert's `LICENSE` and a `NOTICE`; their sha256 in
  `COMPCERT-3.17.sha256`. No CompCert archive is needed.

Not here: CompCert's other files (none under the INRIA non-commercial licence only), Coq's standard library, Flocq,
MenhirLib, any extracted or generated code. Flocq and MenhirLib come from their opam packages, at the versions that
CompCert 3.17 bundles (`opam-libs.sha256`).

## Build

Needs an opam switch with the tested versions OCaml 4.14.0, Coq 8.20.1 and menhir 20240715 (`build.sh` refuses
others unless `--allow-untested-tools`; menhir's Coq back end runs without its version check against MenhirLib) and
the pinned Coq libraries, plus bash, python3, make and diff. For example:

```
opam switch create exporter 4.14.0 && eval $(opam env --switch=exporter)
opam repo add coq-released https://coq.inria.fr/opam/released
opam install coq.8.20.1 menhir.20240715 coq-flocq.4.2.1 coq-menhirlib.20240715
./build.sh --opam-switch "$OPAM_SWITCH_PREFIX" [--build-dir DIR] [--jobs 8]
```

`build.sh` checks `compcert-3.17/` against `COMPCERT-3.17.sha256` and the LGPL-dual list (`./build.sh
--check-sources` runs only this check, without any tool); checks that the switch has coq-flocq.4.2.1 coq-menhirlib.20240715 (its opam records:
every Flocq/MenhirLib `.vo` file that Coq loads was installed by these packages, their `.v` sources, when installed,
match `opam-libs.sha256`, and Coq reports the expected library versions); runs the LGPL-only extraction with your
Coq (Flocq, MenhirLib and the standard library from your installation); prints the link gate (every unit linked,
with its licence class and origin: our code, a shipped LGPL-dual CompCert file, or extracted from one, from the opam
Flocq or MenhirLib, or from Coq's standard library; it fails on any other unit, on a shipped file that the build
does not use, and on patched files that differ from their originals by more than `C2C.patch`/`CPragmas.patch`); and
builds `DIR/csyntax2sexp-lgpl` (default DIR: `_build`). `--coq-libs-prefix DIR` takes coq-flocq and coq-menhirlib
from the opam prefix DIR instead of the switch. Run the exporter as the development repository's
`tools/csem-extract.sh` does: `csyntax2sexp-lgpl -fall [-canonical-idents] [-malloc-may-fail] [options] -o out.sexp
file.c`.

## Licences

- Apache-2.0 (`../LICENSE`), Meta Platforms, Inc. and affiliates: `compcert-port/tools/lgpl-exporter/CInitData.ml`, `compcert-port/tools/lgpl-exporter/Clflags.ml`, `compcert-port/tools/lgpl-exporter/Configuration.ml`, `compcert-port/tools/lgpl-exporter/Debug.ml`, `compcert-port/tools/lgpl-exporter/Timing.ml`, `compcert-port/tools/lgpl-exporter/Version.ml`, `compcert-port/tools/lgpl-exporter/lgpl_provenance.py`, `build.sh`, `COMPCERT-3.17.sha256`, `opam-libs.sha256`,
  `compcert-3.17/NOTICE`, this README.
- LGPL-2.1-or-later (`COPYING.LGPL-2.1`), derived from CompCert 3.17 files (each begins with a dated modification
  notice and the original CompCert notices): `compcert-port/tools/ExportSexp.ml`, `compcert-port/tools/lgpl-exporter/ExportSexpLgplDriver.ml`, `compcert-port/tools/lgpl-exporter/extraction_lgpl.v`, `compcert-port/tools/lgpl-exporter/C2C.ml`, `compcert-port/tools/lgpl-exporter/CPragmas.ml`, and the patches `C2C.patch`, `CPragmas.patch`.
- LGPL-2.1-or-later (`COPYING.LGPL-2.1`), CompCert 3.17's own files, verbatim, under the LGPL option of their dual
  licence: `compcert-3.17/` (its `NOTICE`; `compcert-3.17/LICENSE` is CompCert's licence file).
- Used but not shipped: Flocq (opam `coq-flocq`) and MenhirLib (opam `coq-menhirlib`), LGPL-3.0-or-later; Coq's
  standard library, LGPL-2.1; OCaml's standard library and menhir's `menhirLib`, from your switch.
