#!/usr/bin/env bash
set -eu
cd /content/low19/checkpoints/compromise_generic_20261201
export PYTHONPATH="$PWD" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
one() {
    local stem=/content/low19-path-$(IFS=-; echo "$*") rc=0
    python3 -u /content/path_anchor.py "$@" "$stem.json" >"$stem.log" 2>&1 || rc=$?
    echo "$rc" >"$stem.rc"; tail -n1 "$stem.log"
}
export -f one
for s in 22 23 24 25 26 27 28; do for r in 1 2; do for k in P Q; do
    echo "$r $s $k 0 18 2"
done; done; done | xargs -n6 -P4 bash -c 'one "$@"' _
for r in 1 2; do for z in '0 7' '8 11' '12 15' '16 18'; do for k in P Q; do
    echo "$r 22 $k $z 2"
done; done; done | xargs -n6 -P4 bash -c 'one "$@"' _
