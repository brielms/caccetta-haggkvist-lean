#!/usr/bin/env bash
set -eu
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
cp /content/tri17-stars.py single_return_stars.py
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
job() {
 t=$1;focus=$2;mode=$3;count=$4
 opt=(--threshold); [[ "$t" == all ]] || opt+=(--t "$t")
 [[ "$mode" != cone ]] || opt+=(--cone)
 [[ "$count" == all ]] || opt+=(--count "$count")
 p="/content/tri17-stars-$t-$focus-$mode-$count"
 python3 -u single_return_stars.py 17 --focus "$focus" "${opt[@]}" --out "$p.json" >"$p.log" 2>&1
}
export -f job
printf '%s\n' 'all 01 lp all' 'all 0 cone all' 'all 01 lp 4' '1 01 lp all' '8 01 lp all' '15 01 lp all' 'all 0123 lp all' | xargs -n4 -P2 bash -c 'job "$@"' _
