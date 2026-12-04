#!/usr/bin/env bash
set -eu
cd /content/low19/checkpoints/compromise_generic_20261201
export PYTHONPATH="$PWD" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for r in 1 2; do for s in 20 21 22 23; do
    p=/content/low19-port-score-$r-$s
    LOW19_PATH_CAP=$s python3 -u /content/port_cover.py single "$r" "$p.json" >"$p.log" 2>&1
done; done
one() {
    local r=$1 s=$2 lo=$3 hi=$4 stem=/content/low19-max-score-$1-$2-$3-$4 rc=0
    python3 -u /content/neutral_anchor.py "$r" "$lo" "$hi" 0 18 3 "$stem.json" --score "$s" --maximum >"$stem.log" 2>&1 || rc=$?
    echo "$rc" >"$stem.rc"; tail -n1 "$stem.log"
}
export -f one
for s in 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36; do
    for r in 1 2; do echo "$r $s 0 18"; done
done | xargs -n4 -P2 bash -c 'one "$@"' _
