#!/usr/bin/env bash
set -eu
cd /content/low19/checkpoints/compromise_generic_20261201
export PYTHONPATH="$PWD" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
one() {
    local stem=/content/low19-anchor-$(IFS=-; echo "$*") rc=0
    python3 -u /content/neutral_anchor.py "$@" "$stem.json" >"$stem.log" 2>&1 || rc=$?
    echo "$rc" >"$stem.rc"; tail -n1 "$stem.log"
}
export -f one
for r in 1 2; do for q in "$((14-r)) 18" "$((14-r)) $((15-r))" '15 18'; do
    for p in '0 18' '0 6' '7 11' '12 18'; do echo "$r $q $p 3"; done
done; done | xargs -n6 -P2 bash -c 'one "$@"' _
