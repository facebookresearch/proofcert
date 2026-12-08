#!/usr/bin/env bash
# Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
# SPDX-License-Identifier: Apache-2.0
# Kernel replay of every module of the package (README.md): each module's .olean is re-added declaration by
# declaration through Lean's kernel to the environment of its imports (tools/replay_module.lean, the procedure of
# the toolchain's leanchecker, one module exactly). Build first: (cd verifier && lake build).
# Usage: tools/replay.sh [-j N]   (default 4 in parallel; LEAN_NUM_THREADS is honoured)
# REPLAY_TIMES=FILE: also write one line per module to FILE (wall seconds, max RSS KiB, module; GNU time).
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
jobs=4
case "${1:-}" in -j) jobs=${2:?-j needs a number} ;; -j[0-9]*) jobs=${1#-j} ;; "") ;; *) echo "usage: $0 [-j N]"; exit 2 ;; esac
times=${REPLAY_TIMES:+$(realpath -m "$REPLAY_TIMES")}
cd "$root"
mods=$( { echo Release
  (cd compcert-port && find CompCert -name '*.lean' | sed 's/\.lean$//; s#/#.#g')
  (cd verifier && find SafeCompCert -name '*.lean' | sed 's/\.lean$//; s#/#.#g'); } | sort)
n=$(echo "$mods" | grep -c .)
echo "replay: $n modules, $jobs in parallel"
cd verifier
log=$(mktemp); trap 'rm -f "$log"' EXIT
xs=0
[ -z "$times" ] || : >"$times"
export R="$root" T="$times"
echo "$mods" | lake env xargs -P "$jobs" -n 1 sh -c '
  m=$1
  if [ -n "$T" ] && [ -x /usr/bin/time ]; then set -- /usr/bin/time -a -o "$T" -f "%e %M $m"; else set --; fi
  if "$@" lean --run "$R/tools/replay_module.lean" "$m" >/dev/null 2>&1; then echo "OK $m"; else echo "FAIL $m"; fi' _ \
  >"$log" || xs=$?
nok=$(grep -c '^OK ' "$log" || true)
if grep -q '^FAIL ' "$log"; then echo "KERNEL REPLAY FAILED for:"; grep '^FAIL ' "$log" | sed 's/^FAIL /  /'; exit 1; fi
[ "$xs" = 0 ] && [ "$nok" = "$n" ] || { echo "KERNEL REPLAY INCOMPLETE: $nok of $n OK (xargs $xs)"; exit 1; }
echo "replay: OK ($n modules replayed)"
