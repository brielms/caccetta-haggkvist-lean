#!/usr/bin/env bash
set -eu
cd /content/low19/checkpoints/compromise_generic_20261201
export PYTHONPATH="$PWD" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
one() {
    local stem=/content/low19-sat-$(IFS=-; echo "$*") rc=0
    python3 -u /content/path_anchor_sat.py 2 "$@" "$stem.json" --saturated >"$stem.log" 2>&1 || rc=$?
    echo "$rc" >"$stem.rc"; tail -n1 "$stem.log"
}
export -f one
for mode in Tarc Tneutral; do for s in 0 22 24; do for c in '1 18' '1 2' '3 6' '7 18'; do
    echo "$s $mode $c 2"
done; done; done | xargs -n5 -P4 bash -c 'one "$@"' _
for mode in P Q; do for s in 22 23 24 25 26 27 28; do for c in '4 9' '10 13' '14 18'; do
    echo "$s $mode $c 2"
done; done; done | xargs -n5 -P4 bash -c 'one "$@"' _
for mode in Tarc Tneutral; do echo "0 $mode 1 18 3"; done | xargs -n5 -P2 bash -c 'one "$@"' _
