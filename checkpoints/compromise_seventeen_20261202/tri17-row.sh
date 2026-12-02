#!/usr/bin/env bash
set -eu
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
cp /content/tri17-row-root.py root_budget_flags.py
cp /content/tri17-row-moments.py pair_moments.py
cp /content/tri17-row-probe.py row_neutral_flags.py
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
 local case=$1 m=$2 k=$3 typ=$4
 local out=/content/tri17-row-$case-$m-$k-$typ
 opt=(); [[ "$typ" != cone ]] || opt+=(--cone)
 python3 -u row_neutral_flags.py 51 17 18 1 "$k" "$m" --seconds 140 --out "$out.json" --case "$case" "${opt[@]}" >"$out.log" 2>&1
}
branch() {
 local b=$1 m=$2
 for k in 3 4; do
   run "$b" "$m" "$k" lp
   [[ ! -s /content/tri17-row-$b-$m-$k-lp.json ]] || return 0
 done
 run "$b" "$m" 4 cone
}
export -f run branch
printf '%s\n' 'all -1' 'exception -1' 'all 4' 'exception 4' | xargs -n2 -P2 bash -c 'branch "$@"' _
