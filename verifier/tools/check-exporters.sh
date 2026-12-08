#!/usr/bin/env bash
# Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

#USAGE-BEGIN
# Differential check of the Rust (csyntax2sexp-rs) and OCaml/Coq (csyntax2sexp-lgpl)
# C -> s-expression exporters on one or more C files.
#
# Usage:
#   verifier/tools/check-exporters.sh [options] file1.c [file2.c ...]
#
# Options:
#   --cflags "..."        extra exporter flags (e.g. "-I include -DN=4"); repeatable
#   --name-ids            pass -canonical-idents to both exporters
#   --no-malloc-may-fail  omit -malloc-may-fail (default: pass -malloc-may-fail)
#   --rust BIN            path to csyntax2sexp-rs (default: auto-built from
#                         compcert-port/tools/csyntax2sexp-rs)
#   --ocaml BIN           path to csyntax2sexp-lgpl (default: $CSYNTAX2SEXP_LGPL,
#                         exporter/_build/csyntax2sexp-lgpl, or
#                         compcert-port/tools/csyntax2sexp-lgpl)
#   -h, --help            show this message
#USAGE-END
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)          # verifier/tools
verifier=$(dirname "$here")
root=$(dirname "$verifier")                   # repository root
port=$root/compcert-port

usage() { sed -n '/^#USAGE-BEGIN/,/^#USAGE-END/p' "$0" | sed '1d;$d' | sed 's/^# \{0,1\}//'; }
die() { echo "check-exporters: $*" >&2; exit 1; }
need() { [ $# -ge 2 ] && [ -n "$2" ] || die "option $1 needs a value"; }

cflags=()
nameids=0
malloc_may_fail=1
rust_bin=
ocaml_bin=
files=()
while [ $# -gt 0 ]; do
  case "$1" in
    --cflags)
      need "$@"
      # shellcheck disable=SC2206
      cflags+=($2)
      shift 2
      ;;
    --name-ids) nameids=1; shift ;;
    --no-malloc-may-fail) malloc_may_fail=0; shift ;;
    --rust) need "$@"; rust_bin=$2; shift 2 ;;
    --ocaml) need "$@"; ocaml_bin=$2; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    --) shift; files+=("$@"); break ;;
    -*) usage >&2; die "unknown option $1" ;;
    *) files+=("$1"); shift ;;
  esac
done
[ ${#files[@]} -ge 1 ] || { usage >&2; exit 2; }

# 1. Locate (or build) the Rust exporter.
if [ -z "$rust_bin" ]; then
  crate=$port/tools/csyntax2sexp-rs
  rust_bin=$crate/target/release/csyntax2sexp-rs
  fresh=1
  if [ ! -x "$rust_bin" ]; then
    fresh=0
  else
    for s in "$crate/Cargo.toml" "$crate"/src/*.rs; do
      if [ "$s" -nt "$rust_bin" ]; then fresh=0; break; fi
    done
  fi
  if [ "$fresh" = 0 ]; then
    echo "check-exporters: building $rust_bin"
    ( cd "$crate" && cargo build --release -q ) || die "cargo build --release failed in $crate"
  fi
fi
[ -x "$rust_bin" ] || die "Rust exporter not executable: $rust_bin"

# 2. Locate the OCaml/Coq exporter.
if [ -z "$ocaml_bin" ]; then
  for cand in "${CSYNTAX2SEXP_LGPL:-}" "$root/exporter/_build/csyntax2sexp-lgpl" "$port/tools/csyntax2sexp-lgpl"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      ocaml_bin=$cand
      break
    fi
  done
fi
if [ -z "$ocaml_bin" ] || [ ! -x "$ocaml_bin" ]; then
  if [ -x "$root/exporter/build.sh" ]; then
    die "OCaml/Coq exporter not built (checked $root/exporter/_build/csyntax2sexp-lgpl and $port/tools/csyntax2sexp-lgpl). Build it with: (cd $root/exporter && ./build.sh --opam-switch \"\$OPAM_SWITCH_PREFIX\") — see exporter/README.md — or pass --ocaml BIN"
  else
    die "OCaml/Coq exporter not built (checked $port/tools/csyntax2sexp-lgpl). Build it with: bash $port/tools/build-csyntax2sexp-lgpl.sh, or pass --ocaml BIN"
  fi
fi

args=(-fall "-Wp,-fmacro-prefix-map=$root/=" "-Wp,-fmacro-prefix-map=$verifier/=")
[ "$malloc_may_fail" = 0 ] || args+=(-malloc-may-fail)
[ "$nameids" = 0 ] || args+=(-canonical-idents)
if [ ${#cflags[@]} -gt 0 ]; then
  args+=("${cflags[@]}")
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "check-exporters: rust=$rust_bin"
echo "check-exporters: ocaml=$ocaml_bin"

bad=0
checked=0
for f in "${files[@]}"; do
  [ -f "$f" ] || die "no such file: $f"
  cabs=$(cd "$(dirname "$f")" && pwd)/$(basename "$f")
  checked=$((checked + 1))
  set +e
  "$rust_bin" "${args[@]}" -o "$tmp/rust.sexp" "$cabs" >"$tmp/rust.err" 2>&1
  rc_r=$?
  "$ocaml_bin" "${args[@]}" -o "$tmp/ocaml.sexp" "$cabs" >"$tmp/ocaml.err" 2>&1
  rc_o=$?
  set -e
  if [ "$rc_r" = 0 ] && [ "$rc_o" = 0 ]; then
    if cmp -s "$tmp/rust.sexp" "$tmp/ocaml.sexp"; then
      bytes=$(wc -c < "$tmp/rust.sexp" | tr -d ' ')
      echo "OK        $f (byte-identical, ${bytes} bytes)"
    else
      bad=$((bad + 1))
      echo "DIFF      $f"
      diff -u "$tmp/ocaml.sexp" "$tmp/rust.sexp" | head -n 40 >&2 || true
    fi
  elif [ "$rc_r" != 0 ] && [ "$rc_o" != 0 ]; then
    echo "OK        $f (both rejected: rust=$rc_r, ocaml=$rc_o)"
  else
    bad=$((bad + 1))
    echo "MISMATCH  $f (rust=$rc_r, ocaml=$rc_o)"
    [ "$rc_r" = 0 ] || { echo "  rust stderr:" >&2; head -n 10 "$tmp/rust.err" | sed 's/^/    /' >&2; }
    [ "$rc_o" = 0 ] || { echo "  ocaml stderr:" >&2; head -n 10 "$tmp/ocaml.err" | sed 's/^/    /' >&2; }
  fi
done

echo "check-exporters: $checked file(s), $bad failure(s)"
[ "$bad" = 0 ]
