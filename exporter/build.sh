#!/bin/bash
# Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
# SPDX-License-Identifier: Apache-2.0
# Build csyntax2sexp-lgpl, the licence-clean C -> s-expression exporter, from the sources of this directory, the
# CompCert 3.17 files shipped in compcert-3.17/ and the user's opam switch (README.md of this directory). Adapted from
# the development repository's compcert-port/tools/build-csyntax2sexp-lgpl.sh (the same steps, the same link gate);
# shipped as `exporter/build.sh` of the release package by tools/release/export.sh. No CompCert archive is needed
# (maintainer decision of 2026-11-09).
#
#   ./build.sh [--opam-switch DIR] [--coq-libs-prefix DIR] [--build-dir DIR] [--out FILE] [--jobs N]
#              [--allow-untested-tools]
#   ./build.sh --check-sources [--build-dir DIR]
#
# 1. checks compcert-3.17/: exactly the files listed in COMPCERT-3.17.sha256 (CompCert's LICENSE and the LGPL-dual
#    files the exporter uses, verbatim from CompCert 3.17), each with its pinned sha256, plus our NOTICE; and every
#    file but LICENSE is on the LGPL-dual list of that LICENSE (lgpl_provenance.py refuses any other file, Flocq and
#    MenhirLib included); a symbolic link anywhere in compcert-3.17/ (file or directory) is refused.
#    `--check-sources` stops here (no tool needed);
# 2. checks the opam switch: OCaml, Coq and menhir must be the tested versions pinned in opam-libs.sha256 (OCaml
#    4.14.0, Coq 8.20.1, menhir 20240715 (CompCert 3.17's MenhirLib); menhir's Coq back end runs with --coq-no-version-check against MenhirLib
#    20240715, so another menhir is untested): another version is refused unless --allow-untested-tools (then a
#    warning); and the opam packages of Flocq and MenhirLib at the versions pinned in opam-libs.sha256
#    (coq-flocq 4.2.1, coq-menhirlib 20240715, the versions bundled with CompCert 3.17): installed in the switch
#    (`--coq-libs-prefix DIR`: in the opam prefix DIR instead, e.g. another switch; default the switch), every .vo
#    under user-contrib/Flocq and user-contrib/MenhirLib installed by those packages (their opam .changes records),
#    with the sizes of the opam records, the installed .v sources, when the package installs them, with the pinned
#    sha256, and the library versions themselves checked by coqc (Flocq_version = 40201,
#    MenhirLib.Version.require_20240715); Coq's other library locations ($XDG_DATA_HOME/coq, $XDG_DATA_DIRS/coq,
#    COQPATH) are neutralised for every Coq command of the build;
# 3. runs the LGPL-only extraction (tools/lgpl-exporter/extraction_lgpl.v) with the user's coqc on the shipped .v
#    files; Flocq, MenhirLib and Coq's standard library come from the user's installation;
# 4. generates the lexers and parsers with ocamllex and menhir, collects the units of the driver's dependency
#    closure, and runs the link gate (lgpl_provenance.py check): every unit must be our code, a shipped LGPL-dual
#    file (verbatim, or generated from one), or extracted from a shipped LGPL-dual file, the opam Flocq or MenhirLib
#    (external, LGPL-3+, not shipped) or Coq's standard library; the patched copies C2C.ml and CPragmas.ml must
#    differ from the shipped originals exactly by C2C.patch and CPragmas.patch; and every shipped CompCert file
#    must be used by the build;
# 5. compiles and links with ocamlopt (menhirLib located with ocamlfind, else in the switch), then a smoke test.
# Needs: bash, python3, make, diff, and an opam switch with OCaml 4.14.0, Coq 8.20.1, menhir (20240715 used by the
# development repository), coq-flocq.4.2.1 and coq-menhirlib.20240715; `--opam-switch DIR` (default
# $OPAM_SWITCH_PREFIX).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
ours=$here/compcert-port/tools/lgpl-exporter
ccsrc=$here/compcert-3.17
switch=${OPAM_SWITCH_PREFIX:-} libprefix="" bdir=$here/_build out="" jobs=8 check_only=0 untested_ok=0
while [ $# -gt 0 ]; do
  case $1 in
    --check-sources) check_only=1; shift ;;
    --opam-switch) switch=${2:?}; shift 2 ;;
    --coq-libs-prefix) libprefix=${2:?}; shift 2 ;;
    --build-dir) bdir=${2:?}; shift 2 ;;
    --out) out=${2:?}; shift 2 ;;
    --jobs) jobs=${2:?}; shift 2 ;;
    --allow-untested-tools) untested_ok=1; shift ;;
    *) echo "usage: $0 [--check-sources] [--opam-switch DIR] [--coq-libs-prefix DIR] [--build-dir DIR] [--out FILE] [--jobs N] [--allow-untested-tools]" >&2; exit 2 ;;
  esac
done
mkdir -p "$bdir"
bdir=$(cd "$bdir" && pwd)
out=${out:-$bdir/csyntax2sexp-lgpl}
prov="python3 -I $ours/lgpl_provenance.py"
arch_dirs=x86,x86_64

# 1. The shipped CompCert files: exactly the pinned ones, verbatim, LGPL-dual.
python3 -I - "$ccsrc" "$here/COMPCERT-3.17.sha256" <<'PY'
import hashlib, os, sys
src, pinned = sys.argv[1:3]
want = {}
with open(pinned, encoding="utf-8") as f:
    for line in f:
        if line.strip():
            h, rel = line.rstrip("\n").split("  ", 1)
            want[rel] = h
have, bad = set(), []
if os.path.islink(src):
    sys.exit("build.sh: compcert-3.17 is a symbolic link")
for root, dirs, fs in os.walk(src):
    for name in dirs:
        if os.path.islink(os.path.join(root, name)):
            bad.append("%s: a symbolic link (directory)" % os.path.relpath(os.path.join(root, name), src))
    for name in fs:
        p = os.path.join(root, name)
        rel = os.path.relpath(p, src)
        if rel == "NOTICE":
            continue
        have.add(rel)
        if os.path.islink(p) or not os.path.isfile(p):
            bad.append("%s: not a regular file" % rel)
        elif rel not in want:
            bad.append("%s: not listed in COMPCERT-3.17.sha256" % rel)
        elif hashlib.sha256(open(p, "rb").read()).hexdigest() != want[rel]:
            bad.append("%s: sha256 differs from COMPCERT-3.17.sha256 (not the CompCert 3.17 file)" % rel)
for rel in sorted(set(want) - have):
    bad.append("%s: missing" % rel)
if bad:
    for b in bad:
        print("build.sh: compcert-3.17/" + b, file=sys.stderr)
    sys.exit("build.sh: compcert-3.17/ is not the set of CompCert 3.17 files this package was made with")
print("compcert-3.17/: the %d pinned files match COMPCERT-3.17.sha256" % len(want))
PY
$prov select --src "$ccsrc" --arch-dirs "$arch_dirs" > "$bdir/select.txt" ||
  { echo "build.sh: compcert-3.17/ holds a file that is not licence-clean (above)" >&2; exit 1; }
echo "compcert-3.17/: every file is on the LGPL-dual list of CompCert 3.17's LICENSE"
[ "$check_only" = 0 ] || exit 0

# 2. The opam switch, and the opam packages of Flocq and MenhirLib.
[ -n "$switch" ] && [ -d "$switch/bin" ] || { echo "build.sh: no opam switch (--opam-switch DIR or OPAM_SWITCH_PREFIX)" >&2; exit 2; }
switch=$(cd "$switch" && pwd)
libprefix=$(cd "${libprefix:-$switch}" && pwd)
export PATH=$switch/bin:$PATH OPAM_SWITCH_PREFIX=$switch OCAMLPATH=$switch/lib
export CAML_LD_LIBRARY_PATH=$switch/lib/stublibs:$switch/lib/ocaml/stublibs:$switch/lib/ocaml
for t in ocamlopt ocamllex ocamldep menhir coqc coqdep make python3 diff; do
  command -v "$t" >/dev/null || { echo "build.sh: $t not found" >&2; exit 2; }
done
v_ocaml=$(ocamlopt -version | tr -d '\r')
v_coq=$(coqc --version | sed -n '1s/.*version \([^ ]*\).*/\1/p')
v_menhir=$(menhir --version | sed -n 's/.*version \([0-9]*\).*/\1/p')
t_ocaml=$(sed -n 's/^# tool ocaml //p' "$here/opam-libs.sha256")
t_coq=$(sed -n 's/^# tool coq //p' "$here/opam-libs.sha256")
t_menhir=$(sed -n 's/^# tool menhir //p' "$here/opam-libs.sha256")
[ -n "$t_ocaml" ] && [ -n "$t_coq" ] && [ -n "$t_menhir" ] ||
  { echo "build.sh: opam-libs.sha256 does not name the tested tool versions" >&2; exit 2; }
echo "tools: OCaml $v_ocaml, Coq $v_coq, menhir $v_menhir (tested: OCaml $t_ocaml, Coq $t_coq, menhir $t_menhir)"
if [ "$v_ocaml/$v_coq/$v_menhir" != "$t_ocaml/$t_coq/$t_menhir" ]; then
  if [ "$untested_ok" = 1 ]; then
    echo "build.sh: WARNING: untested tool versions (--allow-untested-tools): compare the s-expressions with the tested build" >&2
  else
    echo "build.sh: untested tool versions: OCaml $v_ocaml, Coq $v_coq, menhir $v_menhir; the tested ones are OCaml $t_ocaml, Coq $t_coq, menhir $t_menhir (opam install ocaml.$t_ocaml coq.$t_coq menhir.$t_menhir; or --allow-untested-tools)" >&2
    exit 2
  fi
fi
if command -v ocamlfind >/dev/null && menhir_dir=$(ocamlfind query menhirLib 2>/dev/null); then :; else
  menhir_dir=$switch/lib/menhirLib
fi
[ -f "$menhir_dir/menhirLib.cmxa" ] || { echo "build.sh: no menhirLib.cmxa in $menhir_dir" >&2; exit 2; }
# Coq also loads libraries from $XDG_DATA_HOME/coq and $XDG_DATA_DIRS/coq (defaults ~/.local/share,
# /usr/local/share:/usr/share): pointed at an empty directory for every Coq command of the build, so that only the
# switch's user-contrib (or the prefix's, through COQPATH) provides Flocq and MenhirLib.
for d in "${XDG_DATA_HOME:-${HOME:-/nonexistent}/.local/share}" $(echo "${XDG_DATA_DIRS:-/usr/local/share:/usr/share}" | tr ':' ' '); do
  for l in Flocq MenhirLib; do
    [ ! -e "$d/coq/$l" ] || echo "build.sh: note: $d/coq/$l exists; ignored (XDG data directories neutralised)"
  done
done
mkdir -p "$bdir/xdg-empty"
export XDG_DATA_HOME=$bdir/xdg-empty XDG_DATA_DIRS=$bdir/xdg-empty
unset COQPATH
coqlib=$(coqc -where | tr -d '\r')
libroot=$libprefix/lib/coq/user-contrib
if [ "$(realpath -m "$libroot")" != "$(realpath -m "$coqlib/user-contrib")" ]; then
  for l in Flocq MenhirLib; do
    [ ! -e "$coqlib/user-contrib/$l" ] ||
      { echo "build.sh: $coqlib/user-contrib/$l exists too: two copies of $l (--coq-libs-prefix)" >&2; exit 2; }
  done
  export COQPATH=$libroot
fi
python3 -I - "$libprefix" "$libroot" "$here/opam-libs.sha256" "$bdir/ext-allowed.txt" <<'PY'
import hashlib, os, re, sys
prefix, root, pinned, allowed_out = sys.argv[1:5]
pkgs, pins = [], {}
with open(pinned, encoding="utf-8") as f:
    for line in f:
        line = line.rstrip("\n")
        m = re.fullmatch(r"# package (\S+) (\S+) (Flocq|MenhirLib)", line)
        if m:
            pkgs.append(m.groups())
        elif line.strip() and not line.startswith("#"):
            h, rel = line.split("  ", 1)
            pins[rel] = h
if sorted(p[2] for p in pkgs) != ["Flocq", "MenhirLib"]:
    sys.exit("build.sh: opam-libs.sha256 does not name the packages of Flocq and MenhirLib")
state = os.path.join(prefix, ".opam-switch", "switch-state")
try:
    text = open(state, encoding="utf-8").read()
except OSError:
    sys.exit("build.sh: %s: no opam switch state (is %s an opam switch?)" % (state, prefix))
m = re.search(r"^installed:\s*\[(.*?)\]", text, re.S | re.M)
installed = set(re.findall(r'"([^"]+)"', m.group(1))) if m else set()
allowed, probs = [], []
for name, version, lib in pkgs:
    if name + "." + version not in installed:
        have = sorted(x for x in installed if x.startswith(name + "."))
        probs.append("opam package %s.%s is not installed in %s (installed: %s); install it with `opam install "
                     "%s.%s`" % (name, version, prefix, ", ".join(have) or "none", name, version))
        continue
    changes = os.path.join(prefix, ".opam-switch", "install", name + ".changes")
    try:
        ctext = open(changes, encoding="utf-8").read()
    except OSError:
        probs.append("%s: missing (the opam record of the files that %s installed)" % (changes, name))
        continue
    pre = "lib/coq/user-contrib/" + lib + "/"
    sizes = {p[len("lib/coq/user-contrib/"):]: int(sz) for p, sz in
             re.findall(r'^\s*"([^"]+)"\s*\{"F:S(\d+)', ctext, re.M) if p.startswith(pre)}
    files = set(sizes)
    vos = sorted(f for f in files if f.endswith(".vo"))
    if not vos:
        probs.append("%s installed no .vo under %s" % (name, pre))
    allowed += vos
    for d, _, fs in os.walk(os.path.join(root, lib)):
        for fn in fs:
            if fn.endswith(".vo"):
                rel = os.path.relpath(os.path.join(d, fn), root)
                if rel not in files:
                    probs.append("%s/%s: not installed by %s.%s (opam .changes)" % (root, rel, name, version))
                elif os.path.getsize(os.path.join(d, fn)) != sizes[rel]:
                    probs.append("%s/%s: size differs from the opam record of %s.%s (replaced after installation?)"
                                 % (root, rel, name, version))
    nsrc = 0
    for rel, h in sorted(pins.items()):
        if not rel.startswith(lib + "/"):
            continue
        if rel[:-2] + ".vo" not in files:
            probs.append("%s.%s did not install %s" % (name, version, rel[:-2] + ".vo"))
        p = os.path.join(root, rel)
        if rel in files and os.path.isfile(p):
            nsrc += 1
            if hashlib.sha256(open(p, "rb").read()).hexdigest() != h:
                probs.append("%s: sha256 differs from opam-libs.sha256" % p)
    print("opam package %s.%s: %d .vo files under user-contrib/%s; %s" % (
        name, version, len(vos), lib, ("%d installed .v sources match opam-libs.sha256" % nsrc) if nsrc else
        "no .v source installed (version and .vo provenance checked only)"))
if probs:
    for p in probs:
        print("build.sh: " + p, file=sys.stderr)
    sys.exit("build.sh: the opam packages of Flocq and MenhirLib are not the pinned ones (opam-libs.sha256)")
with open(allowed_out, "w") as o:
    o.write("\n".join(allowed) + "\n")
PY
vc=$bdir/version-check
rm -rf "$vc"; mkdir -p "$vc"
printf '%s\n' 'Require Import BinNat.' 'From Flocq Require Version.' \
  'Check (eq_refl 40201%N : Flocq.Version.Flocq_version = 40201%N).' \
  'From MenhirLib Require Version.' 'Check MenhirLib.Version.require_20240715.' > "$vc/VersionCheck.v"
(cd "$vc" && coqc -q VersionCheck.v > check.log 2>&1) ||
  { cat "$vc/check.log" >&2; echo "build.sh: coqc does not load Flocq 4.2.1 and MenhirLib 20240715" >&2; exit 1; }
echo "coqc loads Flocq 4.2.1 and MenhirLib 20240715 from $libroot"

rm -rf "$bdir/src" "$bdir/obj" "$bdir/extraction-work"
mkdir -p "$bdir/src/CompCert-3.17" "$bdir/obj"
obj=$bdir/obj
manifest=$obj/MANIFEST
ext=(--ext-root "$libroot" --ext-allowed "$bdir/ext-allowed.txt")

# 3. The LGPL-only extraction (as in the development repository's build: CompCert's coqc options,
# cparser/Parser.v generated from Parser.vy), with Flocq and MenhirLib from the opam packages.
(cd "$ccsrc" && cp -p --parents $(find . -type f ! -name NOTICE | sed 's|^\./||') "$bdir/src/CompCert-3.17/")
src=$bdir/src/CompCert-3.17
mapfile -t coqsrc < <(sed -n 's/^coq:\([^\t]*\)\t.*/\1/p' "$bdir/select.txt")
coqinc=(-R lib compcert.lib -R common compcert.common -R x86_64 compcert.x86_64 -R x86 compcert.x86
        -R cfrontend compcert.cfrontend -R cparser compcert.cparser)
w=$bdir/extraction-work
mkdir -p "$w/src"
(cd "$src" && cp --parents "${coqsrc[@]}" "$w/src/")
cp "$ours/extraction_lgpl.v" "$w/src/"
# coqdep names the installed .vo of Flocq/MenhirLib by absolute paths: dropped, so that make never touches them.
(cd "$w/src" && menhir --coq --coq-no-version-check cparser/Parser.vy >/dev/null &&
   coqdep "${coqinc[@]}" $(find . -name '*.v' | sort) 2>/dev/null | sed -E 's#[[:space:]]/[^[:space:]]+##g' > .depend)
{
  echo "INC=${coqinc[*]}"
  echo "OPTS=-q -w -unused-pattern-matching-variable -w -deprecated-since-8.19 -w -deprecated-since-8.20 -w -deprecated-from-Coq -w -deprecated-instance-without-locality -w -undeclared-scope -w -deprecated-syntactic-definition -w -deprecated-since-9.0 -w -deprecated-native-compiler-option -native-compiler no"
  echo "%.vo: %.v"
  printf '\tcoqc $(INC) $(OPTS) $<\n'
  echo "include .depend"
} > "$w/src/Makefile.lgpl"
deps=$(sed -n 's/^extraction_lgpl\.vo[^:]*:\(.*\)/\1/p' "$w/src/.depend" | tr ' ' '\n' | grep '\.vo$' | grep -v '^/' | tr '\n' ' ')
echo "LGPL-only extraction: compiling the shipped .v files that extraction_lgpl.v needs ($(echo $deps | wc -w) direct dependencies)"
# shellcheck disable=SC2086
make -C "$w/src" -f Makefile.lgpl -j"$jobs" $deps > "$w/make.log" 2>&1 ||
  { tail -20 "$w/make.log" >&2; echo "LGPL-only extraction: coqc failed ($w/make.log)" >&2; exit 1; }
mkdir -p "$w/src/extraction"
(cd "$w/src" && coqc -q "${coqinc[@]}" -w -change-dir-deprecated -w -extraction-default-directory \
   -w -deprecated-from-Coq -w +extraction-axiom-to-realize extraction_lgpl.v) > "$w/extraction.log" 2>&1 ||
  { tail -20 "$w/extraction.log" >&2; echo "LGPL-only extraction failed ($w/extraction.log)" >&2; exit 1; }
! grep -l 'AXIOM TO BE REALIZED' "$w/src/extraction/"*.ml ||
  { echo "LGPL-only extraction: an axiom must be realized (files above)" >&2; exit 1; }
mv "$w/src/extraction" "$w/extraction"
{ echo "driver $(sha256sum < "$ours/extraction_lgpl.v" | cut -d' ' -f1)"
  (cd "$w/src" && find . -name '*.vo' | sed 's|^\./||; s|\.vo$|.v|; s|^|v |' | sort)
} > "$w/PROVENANCE"
xdir=$w
$prov extracted --src "$ccsrc" "${ext[@]}" --xdir "$xdir" --arch-dirs "$arch_dirs" >> "$bdir/select.txt"

# 4. The build directory: our files, the shipped CompCert files, the generated and the extracted ones.
: > "$manifest"
for f in "$ours"/*.ml "$ours"/*.mli "$here/compcert-port/tools/ExportSexp.ml"; do
  [ -f "$f" ] || continue
  cp "$f" "$obj/"
  printf '%s\tours:%s\n' "$(basename "$f")" "${f#"$here"/}" >> "$manifest"
done
gen_menhir() {
  (cd "$src" && menhir --table -v --no-stdlib -la 1 cparser/pre_parser.mly >/dev/null 2>&1) &&
  (cd "$src/cparser" && menhir --table pre_parser.mly -v --no-stdlib -la 1 -v -la 2 \
       --compile-errors handcrafted.messages > pre_parser_messages.ml 2>/dev/null)
}
menhir_done=0
while IFS=$'\t' read -r origin output; do
  base=$(basename "$output")
  if [ -e "$ours/$base" ]; then continue; fi
  [ ! -e "$obj/$base" ] || { echo "name clash in the build directory: $base" >&2; exit 1; }
  case $origin in
    tar:*) cp "$src/${origin#tar:}" "$obj/$base" ;;
    gen:*.mll) (cd "$src" && ocamllex -q "${origin#gen:}") && cp "$src/$output" "$obj/$base" ;;
    gen:*)
      [ "$menhir_done" = 1 ] || { gen_menhir; menhir_done=1; }
      cp "$src/$output" "$obj/$base" ;;
    coq:*) continue ;;
    lgplx:*) cp "$xdir/extraction/${origin#lgplx:}" "$obj/$base" ;;
    *) echo "bad origin $origin" >&2; exit 1 ;;
  esac
  printf '%s\t%s\n' "$base" "$origin" >> "$manifest"
done < "$bdir/select.txt"
# The patched copies of LGPL files differ from the shipped originals exactly by the shipped patches (the patch body
# from its `--- ` line: the lines before it are the patch's notice).
for f in C2C CPragmas; do
  diff -u --label "a/cfrontend/$f.ml" --label "b/compcert-port/tools/lgpl-exporter/$f.ml" \
    "$src/cfrontend/$f.ml" "$ours/$f.ml" > "$bdir/$f.patch" || true
  cmp -s "$bdir/$f.patch" <(sed -n '/^--- /,$p' "$ours/$f.patch") ||
    { echo "compcert-port/tools/lgpl-exporter/$f.patch is not the difference between cfrontend/$f.ml and $f.ml" >&2; exit 1; }
done

# The units linked: the dependency closure of the driver, in link order.
cd "$obj"
python3 -I - ExportSexpLgplDriver.ml > "$bdir/closure.txt" <<'PY'
import os, subprocess, sys
present = {f for f in os.listdir(".") if f.endswith(".ml") or f.endswith(".mli")}
def unit_file(mod):
    for ext in (".ml", ".mli"):
        for f in (mod + ext, mod[0].lower() + mod[1:] + ext):
            if f in present:
                return f
    return None
todo, seen = [sys.argv[1]], set()
while todo:
    f = todo.pop()
    if f in seen:
        continue
    seen.add(f)
    files = [f] + ([f + "i"] if f.endswith(".ml") and f + "i" in present else [])
    out = subprocess.run(["ocamldep", "-modules"] + files, capture_output=True, text=True, check=True).stdout
    for line in out.splitlines():
        for mod in line.split(":", 1)[1].split():
            u = unit_file(mod)
            if u and u not in seen:
                todo.append(u)
print("\n".join(sorted(seen)))
PY
mapfile -t units < "$bdir/closure.txt"
srcs=()
for u in "${units[@]}"; do
  srcs+=("$u"); case $u in *.ml) [ ! -f "${u}i" ] || srcs+=("${u}i") ;; esac
done
mapfile -t order < <(ocamldep -sort "${srcs[@]}" | tr ' ' '\n' | grep -v '^$')
printf '%s\n' "${order[@]}" > "$bdir/compiled.txt"
printf '%s\n' "${order[@]}" | grep '\.ml$' > "$bdir/linked.txt"

# The link gate.
$prov check --src "$ccsrc" "${ext[@]}" --xdir "$xdir" --arch-dirs "$arch_dirs" --manifest "$manifest" \
  --linked "$bdir/compiled.txt" --ours-root "$here" | tee "$bdir/link-gate.txt"
# Every shipped CompCert file is used: a .v compiled by the extraction (cparser/Parser.v: its source Parser.vy),
# the origin of a compiled unit, an original of a patched copy, or CompCert's LICENSE.
python3 -I - "$ccsrc" "$xdir/PROVENANCE" "$manifest" "$bdir/compiled.txt" <<'PY'
import os, sys
src, provf, manf, compf = sys.argv[1:5]
shipped = set()
for root, dirs, fs in os.walk(src):
    links = [d for d in dirs if os.path.islink(os.path.join(root, d))]
    if links:
        sys.exit("build.sh: symbolic link(s) in compcert-3.17/: " + ", ".join(links))
    for f in fs:
        rel = os.path.relpath(os.path.join(root, f), src)
        if rel != "NOTICE":
            shipped.add(rel)
used = {"LICENSE", "cfrontend/C2C.ml", "cfrontend/CPragmas.ml"}
for line in open(provf):
    k, _, v = line.strip().partition(" ")
    if k == "v":
        used.add("cparser/Parser.vy" if v == "cparser/Parser.v" else v)
compiled = {l.strip() for l in open(compf) if l.strip()}
for line in open(manf):
    name, _, origin = line.rstrip("\n").partition("\t")
    kind, _, rel = origin.partition(":")
    if kind in ("tar", "gen") and name in compiled:
        used.add(rel)
unused = sorted(shipped - used)
if unused:
    sys.exit("build.sh: shipped CompCert files that the build does not use: " + ", ".join(unused))
print("compcert-3.17/: all %d shipped files are used by the build" % len(shipped))
PY

# 5. Compile and link.
flags=(-g -strict-sequence -safe-string -w -a -I "$obj" -I "$menhir_dir" -I +str -I +unix)
for f in "${order[@]}"; do ocamlopt "${flags[@]}" -c "$f"; done
mapfile -t cmx < <(sed 's/\.ml$/.cmx/' "$bdir/linked.txt")
ocamlopt "${flags[@]}" -o "$out" str.cmxa unix.cmxa menhirLib.cmxa "${cmx[@]}"
echo "binary sha256 $(sha256sum < "$out" | cut -d' ' -f1) $out" >> "$bdir/link-gate.txt"
echo "built $out ($(wc -l < "$bdir/linked.txt") units; link gate: $bdir/link-gate.txt)"

smoke=$(mktemp -d)
trap 'rm -rf "$smoke"' EXIT
printf 'int a[3] = {1};\nint main(void) { return a[1]; }\n' > "$smoke/smoke.c"
"$out" -fall -o "$smoke/smoke.sexp" "$smoke/smoke.c"
grep -q '^(program' "$smoke/smoke.sexp" || { echo "exporter smoke test failed" >&2; exit 1; }
echo "exporter smoke test: ok"
