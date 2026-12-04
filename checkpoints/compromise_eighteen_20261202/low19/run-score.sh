#!/usr/bin/env bash
set -eu
cd /content/low19/checkpoints/compromise_generic_20261201
export PYTHONPATH="$PWD" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
job() {
    local r=$1 s=$2 type=$3 stem=/content/low19-score-$1-$2-$3 rc=0
    if [[ $type == lower ]]; then
        python3 -u /content/positive_segments.py "$r" 3 "$((16-r))" --score-cap "$s" --out "$stem.json" >"$stem.log" 2>&1 || rc=$?
    else
        python3 -u /content/neutral_anchor.py "$r" 0 18 0 18 3 "$stem.json" --score "$s" >"$stem.log" 2>&1 || rc=$?
    fi
    echo "$rc" >"$stem.rc"; tail -n1 "$stem.log"
}
export -f job
for s in 19 20 21 22 23 24 25; do for r in 1 2; do echo "$r $s lower"; done; done |
  xargs -n3 -P2 bash -c 'job "$@"' _
for s in 25 26 27 28 29 30; do for r in 1 2; do echo "$r $s upper"; done; done |
  xargs -n3 -P2 bash -c 'job "$@"' _
